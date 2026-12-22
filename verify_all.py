#!/usr/bin/env python3
"""Master zero-float stdlib verification entrypoint for multicolor-overlap-ramsey-bounds."""
import verify_multicolor_simultaneous_overlaps_2026 as v_ov
import verify_beyond_kim_liu_2026 as v_bkl

if __name__ == "__main__":
    v_ov.main()
    v_bkl.main()
