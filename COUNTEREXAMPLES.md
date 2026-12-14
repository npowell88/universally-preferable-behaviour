# What would change the verdict?

Read these as tests of specific inferences. A rival need not satisfy the very premise whose necessity is being debated. The theorem names below are in [ImpositionAudit.lean](checks/ImpositionAudit.lean); the corresponding [check driver](checks/ImpositionChecks.lean) prints the statements.

## “Give everyone the same permission.”

Allow either person to keep, take or guard a bicycle when that person occupies the relevant role. The reciprocal rule permits a completed taking even when the holder objects. It fails the test that both parties could will *that taking*. See `reciprocal` and §6.8 of the [paper](PAPER.md). This is why §1.2 gives a separate argument about the priority of the initiator’s wish.

## “A wish cannot create a permission.”

Imagine the rule already allows taking. Removing Alice’s desire need not remove the permission. The rule in `rival_case` permits both taking and refraining while rejecting a different intervention. No new permission was created, yet the opposed taking remains available.

## “If Bob has not said yes, he must be opposed.”

Keep the loss but leave Bob’s position unsettled. `limits` exhibits a rule that passes the short test and allows the act. Possible willingness does not record an actual yes. `strictly_weaker` separately tests the gap between assent and valid authorization.

## Positive checks

- `boundaries`: contrast a request that leaves access intact with a loss of access. An agreed loan can cause a loss without overriding opposition.
- `witness`: a rule can satisfy the test while leaving defense and abstention available. The test alone does not identify justified defenses.
- `sleeping` and `both`: sleeping does not cancel a known objection. The parallel killing case stipulates settled opposition and compares continued life at the same time in both histories.

[Return to the assumptions](ASSUMPTIONS.md) · [Run the checks](README.md)
