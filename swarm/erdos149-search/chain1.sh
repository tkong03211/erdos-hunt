#!/bin/bash
D=$(cd "$(dirname "$0")" && pwd)
$D/run_range.sh reg4 15 x17 2
$D/run_range.sh d3D4 13 x17 2
$D/run_range.sh d3D4 14 x17 2
$D/run_range.sh reg4 16 x18 2
$D/run_range.sh d3D4 15 x18 2
$D/run_range.sh reg4 17 dec 2
