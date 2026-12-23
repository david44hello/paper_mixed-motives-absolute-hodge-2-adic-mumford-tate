# Cryptographic Timestamp Proof — paper_mixed-motives-absolute-hodge-2-adic-mumford-tate (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_mixed-motives-absolute-hodge-2-adic-mumford-tate (v3)`
- **Proof Package Generated:** `2026-12-23 11:49:09 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `1f77222aed082e9d83f57b80e903b0527c691fb850e4ba5bf392349fce16d904`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 11:49:07 UTC** (signed by DigiCert, serial `0xFC0BEEF8122310416CF1667BA66AE283`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 11:49 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `mixed_motives_absolute_hodge_2_adic_mumford_tate_v3_frozen.pdf` | 761,983 | `b7c1c4a1562022013fb6b9b1440c75151f01ed9f54b8657f4e8777df94028219` |
| `mixed_motives_absolute_hodge_2_adic_mumford_tate_v3.tex` | 127,458 | `bda4612460af15f9edb61934859aa5f7de0a85ef1a7de32835e3757d77e536dd` |
| `mixed_motives_absolute_hodge_2_adic_mumford_tate_v3_source.zip` | 42,677 | `55e56b49f2428335670d64c510abf8d724806d263a5b554f569f87ceb8840d35` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `1f77222aed082e9d83f57b80e903b0527c691fb850e4ba5bf392349fce16d904`) at **`2026-12-23 11:49:07 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `mixed_motives_absolute_hodge_2_adic_mumford_tate_v3_frozen.pdf.tsr` certifies `mixed_motives_absolute_hodge_2_adic_mumford_tate_v3_frozen.pdf` (SHA-256 `b7c1c4a1562022013fb6b9b1440c75151f01ed9f54b8657f4e8777df94028219`) at **`2026-12-23 11:49:07 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `1f77222aed082e9d83f57b80e903b0527c691fb850e4ba5bf392349fce16d904`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `mixed_motives_absolute_hodge_2_adic_mumford_tate_v3_frozen.pdf.ots` certifies `mixed_motives_absolute_hodge_2_adic_mumford_tate_v3_frozen.pdf` (SHA-256 `b7c1c4a1562022013fb6b9b1440c75151f01ed9f54b8657f4e8777df94028219`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25564212
- **GitHub:** https://github.com/david44hello/paper_mixed-motives-absolute-hodge-2-adic-mumford-tate/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25564212`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_mixed-motives-absolute-hodge-2-adic-mumford-tate/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_mixed-motives-absolute-hodge-2-adic-mumford-tate`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `mixed_motives_absolute_hodge_2_adic_mumford_tate_v3_frozen.pdf` and `mixed_motives_absolute_hodge_2_adic_mumford_tate_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
