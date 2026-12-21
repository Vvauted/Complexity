# R113 · Splay launch

[`splay_execute_at`](../../../Examples/Language/Splay/Compiled.lean)
passes `splay_certified key query tree` directly to `ram_execute`.
The caller no longer splits the pair, unfolds `SplayTotal`, packs two
preconditions or converts whole-table range coverage by hand. The goal
already asks for the postcondition, invocation charge and `Within depth`
of one outcome, so the tactic can close it directly.

The full `Input` justifies the source contract. Its representation field
suffices for the weaker resource domain. Word ranges and memory come
from the launch. The caller still supplies range preservation and
`splayDepthBound tree ≤ depth`. The refusal check removes just that
inequality and tries the same launch. Both single and sequence callers
retain their existing interfaces.

The WSL build checked the refusal, the successful launch and the
downstream sequence through `Complete.splay_tree`.
