#!/usr/bin/env python3
"""Fast AST, manifest LF/SHA-256, and tamper-rejection tests for multicolor-overlap-ramsey-bounds."""
from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

import verify_multicolor_simultaneous_overlaps_2026 as v_ov
import verify_beyond_kim_liu_2026 as v_bkl


class TestMulticolorOverlapVerifier(unittest.TestCase):
    def test_ast_and_lean_static_hygiene(self) -> None:
        v_ov.audit_own_ast()
        v_bkl.audit_own_ast()
        v_ov.audit_lean_files()

    def test_manifest_and_1byte_tamper_rejection(self) -> None:
        cnt = v_ov.verify_manifest()
        self.assertGreaterEqual(cnt, 10)
        manifest = json.loads((ROOT / "manifest.json").read_text(encoding="utf-8"))
        orig = manifest["files"][0]["sha256"]
        manifest["files"][0]["sha256"] = ("0" if orig[0] != "0" else "1") + orig[1:]
        with tempfile.TemporaryDirectory() as td:
            bad_mp = Path(td) / "manifest.json"
            bad_mp.write_bytes((json.dumps(manifest, indent=2) + "\n").encode("utf-8"))
            with self.assertRaises(AssertionError):
                v_ov.verify_manifest(bad_mp)

    def test_beyond_kim_liu_tamper_suite(self) -> None:
        v_bkl.test_interval_engine_and_tamper_rejection()
        cert = json.loads(
            (ROOT / "CERT_BEYOND_KIM_LIU_2026.json").read_text(encoding="utf-8"),
            parse_float=v_bkl.reject_json_float,
        )
        v_bkl.verify_live_cert_tamper_rejection(cert)


if __name__ == "__main__":
    unittest.main()
