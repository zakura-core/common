"""Package the benchmark for one development device or a booted simulator."""

from pathlib import Path
import plistlib
import shutil
import subprocess
import uuid

from build import HERE


def xcrun(*args, timeout=90):
    return subprocess.check_output(["xcrun", *args], text=True, timeout=timeout).strip()


def sign_device_app(app, bundle, profile, identity):
    # Use only the supplied local development profile. Keep signing files in scratch.
    content = subprocess.check_output(["security", "cms", "-D", "-i", profile], timeout=30)
    settings = plistlib.loads(content)
    prefix = settings["ApplicationIdentifierPrefix"][0]
    identifier = f"{prefix}.{bundle}"
    allowed = settings["Entitlements"]["application-identifier"]
    if not allowed.endswith("*") or not identifier.startswith(allowed[:-1]):
        raise ValueError("need a wildcard profile covering org.zakura.recoverybench.*")
    entitlements = app.parent / "entitlements.plist"
    entitlements.write_bytes(plistlib.dumps({
        "application-identifier": identifier,
        "com.apple.developer.team-identifier": settings["TeamIdentifier"][0],
    }))
    shutil.copyfile(profile, app / "embedded.mobileprovision")
    subprocess.run(
        ["codesign", "--force", "--sign", identity, "--entitlements", entitlements,
         "--timestamp=none", app],
        check=True, timeout=60,
    )


def package(library, args):
    # A unique bundle keeps cleanup independent of other installed apps.
    bundle = f"org.zakura.recoverybench.run{uuid.uuid4().hex}"
    app = library.parent / "Recovery.app"
    app.mkdir()
    sdk = "iphonesimulator" if args.simulator else "iphoneos"
    target = "arm64-apple-ios16.0" + ("-simulator" if args.simulator else "")
    xcrun("--sdk", sdk, "clang", "-fobjc-arc", "-O2", "-target", target,
          "-isysroot", xcrun("--sdk", sdk, "--show-sdk-path"),
          HERE / "App.m", library, "-framework", "UIKit", "-framework", "Foundation",
          "-framework", "Security", "-framework", "CoreFoundation", "-liconv",
          "-o", app / "Recovery")
    scene = {"UISceneConfigurationName": "Recovery", "UISceneDelegateClassName": "Scene"}
    info = {
        "CFBundleIdentifier": bundle, "CFBundleExecutable": "Recovery",
        "CFBundleName": "Recovery", "CFBundlePackageType": "APPL",
        "CFBundleVersion": "1", "CFBundleShortVersionString": "1.0",
        "MinimumOSVersion": "16.0", "UIDeviceFamily": [1],
        "CFBundleSupportedPlatforms": ["iPhoneSimulator" if args.simulator else "iPhoneOS"],
        "LSRequiresIPhoneOS": True, "UILaunchScreen": {},
        "UIApplicationSceneManifest": {
            "UIApplicationSupportsMultipleScenes": False,
            "UISceneConfigurations": {"UIWindowSceneSessionRoleApplication": [scene]},
        },
    }
    (app / "Info.plist").write_bytes(plistlib.dumps(info))
    if args.device:
        sign_device_app(app, bundle, args.profile, args.identity)
    return app, bundle


def prove(package_info, output, args):
    app, bundle = package_info
    # Never accept a completion marker or proof left by a previous launch.
    run = uuid.uuid4().hex
    params = [run, str(args.samples), str(args.workers)]
    if args.simulator:
        sim = args.simulator
        xcrun("simctl", "install", sim, app)
        try:
            xcrun("simctl", "launch", "--console", sim, bundle, *params, timeout=600)
            data = xcrun("simctl", "get_app_container", sim, bundle, "data")
            shutil.copytree(Path(data) / "Documents" / run, output)
        finally:
            xcrun("simctl", "uninstall", sim, bundle)
        return

    device = ["--device", args.device]
    xcrun("devicectl", "device", "install", "app", *device, app)
    try:
        xcrun("devicectl", "device", "process", "launch", *device, "--console",
              "--timeout", "600", bundle, "--", *params, timeout=620)
        xcrun("devicectl", "device", "copy", "from", *device,
              "--domain-type", "appDataContainer", "--domain-identifier", bundle,
              "--source", f"Documents/{run}", "--destination", output)
    finally:
        xcrun("devicectl", "device", "uninstall", "app", *device, bundle)
