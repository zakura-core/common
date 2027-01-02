#!/usr/bin/env bash
# Set up a machine that times payments for .github/workflows/payment-timings.yml. Run it as
# root on a fresh Ubuntu 24.04 that is used for nothing else, with the public key of the
# workflow as its argument. It can be run again, to change the key or after an edit.
#
# The key can only run one program at a time, under an account without root or network access.
set -euo pipefail
public_key="${1:?usage: payment_bench_setup.sh PUBLIC_KEY}"

cloud-init status --wait >/dev/null || true
export DEBIAN_FRONTEND=noninteractive
apt-get -o DPkg::Lock::Timeout=300 update -qq
apt-get -o DPkg::Lock::Timeout=300 upgrade -y -qq >/dev/null
apt-get -o DPkg::Lock::Timeout=300 install -y -qq nftables python3 unattended-upgrades >/dev/null

# The account that runs CI's programs: no password, no sudo, and no groups but its own.
id bench >/dev/null 2>&1 || useradd --create-home --shell /bin/bash bench
install -d -o root -g bench -m 750 /home/bench/.ssh
install -o root -g bench -m 640 /dev/null /home/bench/.ssh/authorized_keys
echo "restrict $public_key" > /home/bench/.ssh/authorized_keys

# Keys only, and nothing but a command for bench.
cat > /etc/ssh/sshd_config.d/10-payment-bench.conf <<'CONF'
PasswordAuthentication no
KbdInteractiveAuthentication no
PermitRootLogin prohibit-password
Match User bench
    AllowTcpForwarding no
    AllowAgentForwarding no
    AllowStreamLocalForwarding no
    X11Forwarding no
    PermitTunnel no
    PermitTTY no
    ForceCommand /usr/local/bin/payment-bench
CONF
sshd -t && systemctl reload ssh

# Programs from a pull request can't open connections, not even to DigitalOcean's metadata.
cat > /etc/nftables.conf <<'CONF'
#!/usr/sbin/nft -f
flush ruleset
table inet payment_bench {
  chain output {
    type filter hook output priority 0; policy accept;
    meta skuid bench ct state new reject
  }
}
CONF
systemctl enable -q nftables && systemctl restart nftables

# CI sends a tar with an executable `run`. Its stdout and stderr go back, and its status.
cat > /usr/local/bin/payment-bench <<'CMD'
#!/usr/bin/env bash
# One run at a time, since two would disturb each other's times.
set -euo pipefail
exec 9</var/lib/payment-bench/lock
flock -w 10800 9 || { echo 'payment-bench: still busy after 3 hours' >&2; exit 75; }
dir=$(mktemp -d /var/tmp/payment-bench.XXXXXX)
trap 'rm -rf "$dir"' EXIT
head -c 1000000000 | tar -xzf - -C "$dir" --no-same-owner
cd "$dir"
timeout -k 10 5400 ./run 9>&- </dev/null
CMD
chmod 755 /usr/local/bin/payment-bench
install -d -m 755 /var/lib/payment-bench
[ -e /var/lib/payment-bench/lock ] || install -m 644 /dev/null /var/lib/payment-bench/lock

# Updates run at a fixed quiet hour, not at a random one.
for t in apt-daily apt-daily-upgrade; do
  mkdir -p /etc/systemd/system/$t.timer.d
  h=5; [ $t = apt-daily-upgrade ] && h=6
  printf '[Timer]\nOnCalendar=\nOnCalendar=*-*-* %02d:00 UTC\nRandomizedDelaySec=0\n' $h > /etc/systemd/system/$t.timer.d/override.conf
done
systemctl daemon-reload; systemctl restart apt-daily.timer apt-daily-upgrade.timer
if [ -e /var/run/reboot-required ]; then echo 'reboot required'; fi
echo 'setup done'
