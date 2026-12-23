#import <UIKit/UIKit.h>

extern void prove_recovery(const char *path, size_t samples, size_t workers);

@interface App : UIResponder <UIApplicationDelegate>
@end
@implementation App
@end

@interface Scene : UIResponder <UIWindowSceneDelegate>
@property(nonatomic, strong) UIWindow *window;
@end

@implementation Scene
- (void)scene:(UIScene *)scene willConnectToSession:(UISceneSession *)session
      options:(UISceneConnectionOptions *)options {
    self.window = [[UIWindow alloc] initWithWindowScene:(UIWindowScene *)scene];
    UIViewController *controller = [UIViewController new];
    UILabel *label = [[UILabel alloc] initWithFrame:self.window.bounds];
    label.text = @"Measuring Ironwood Recovery…";
    label.textAlignment = NSTextAlignmentCenter;
    controller.view = label;
    self.window.rootViewController = controller;
    [self.window makeKeyAndVisible];
    UIApplication.sharedApplication.idleTimerDisabled = YES;

    NSArray *args = NSProcessInfo.processInfo.arguments;
    // The runner supplies a fresh directory name, sample count and worker count.
    NSString *dir = [[NSHomeDirectory() stringByAppendingPathComponent:@"Documents"]
                     stringByAppendingPathComponent:args[1]];
    if (![[NSFileManager defaultManager] createDirectoryAtPath:dir
                                withIntermediateDirectories:NO attributes:nil error:nil]) {
        exit(EXIT_FAILURE);
    }
    setenv("RAYON_NUM_THREADS", [args[3] UTF8String], 1);
    dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{
        prove_recovery(dir.fileSystemRepresentation, [args[2] integerValue], [args[3] integerValue]);
        exit(EXIT_SUCCESS);
    });
}
@end

int main(int argc, char **argv) {
    @autoreleasepool {
        return UIApplicationMain(argc, argv, nil, NSStringFromClass(App.class));
    }
}
