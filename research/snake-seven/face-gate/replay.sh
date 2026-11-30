#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=".:$LEAN_PATH"
lean -o SnakeForest.olean SnakeForest.lean
lean -o SnakeForestFast.olean SnakeForestFast.lean
lean -o ForestAudit00.olean ForestAudit00.lean
lean -o ForestAudit01.olean ForestAudit01.lean
lean -o ForestAudit02.olean ForestAudit02.lean
lean -o ForestAudit03.olean ForestAudit03.lean
lean -o ForestAudit04.olean ForestAudit04.lean
lean -o ForestAudit05.olean ForestAudit05.lean
lean -o ForestAudit06.olean ForestAudit06.lean
lean -o ForestAudit07.olean ForestAudit07.lean
lean -o ForestAudit08.olean ForestAudit08.lean
lean -o ForestAudit09.olean ForestAudit09.lean
lean -o ForestAudit10.olean ForestAudit10.lean
lean -o ForestAudit11.olean ForestAudit11.lean
lean -o ForestAudit12.olean ForestAudit12.lean
lean -o ForestAudit13.olean ForestAudit13.lean
lean -o ForestAudit14.olean ForestAudit14.lean
lean -o ForestAudit15.olean ForestAudit15.lean
lean -o SevenSnake.olean SevenSnake.lean
lean -o SnakeFaces.olean SnakeFaces.lean
lean -o SnakeForestFull.olean SnakeForestFull.lean
lean -o SnakeComponents.olean SnakeComponents.lean
lean -o SnakeFaceLayouts.olean SnakeFaceLayouts.lean
lean -o SnakeStrongGate.olean SnakeStrongGate.lean
lean -o SevenSnakeChunks.olean SevenSnakeChunks.lean
lean -o SevenSnakeReuse.olean SevenSnakeReuse.lean
lean -o SnakePruneSample.olean SnakePruneSample.lean
lean -o SnakeComponentSample.olean SnakeComponentSample.lean
