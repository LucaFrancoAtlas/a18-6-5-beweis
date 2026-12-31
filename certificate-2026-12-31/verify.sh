#!/bin/sh
# Rebuilds every case and checks every certificate. Needs Rust (cargo) and xz. About 5 minutes on two cores.
set -e
cd "$(dirname "$0")"
mkdir -p work/cert work/links
for f in certificates/*.xz; do xz -dc "$f" > "work/cert/$(basename "$f" .xz)"; done
(cd work/cert && sha256sum -c --quiet ../../certificates/SHA256SUMS)
cargo build --release --manifest-path checker/Cargo.toml
./checker/target/release/check70 classes.txt work/cert --jobs "${JOBS:-2}" --export-links work/links
