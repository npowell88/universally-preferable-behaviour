# Universally Preferable Behaviour: When Does a Rule Prohibit an Act?

**A reconstruction in Lean 4 · Working paper · npowell88**

## Abstract

Alice asks to borrow a bicycle Bob made. Bob declines. Alice could save time and materials by taking it anyway. Can a moral rule treat everyone alike and still allow her to do so? We construct a rule that can. We then identify what excludes the taking: a requirement that certain interventions without valid consent have an independent justification, together with the judgment that the reasons offered in the relevant class of cases do not suffice. We prove the corresponding result for five descriptions of conduct, give a rule that implements it, and show what happens when we remove either premise. An appendix asks a different question: if no one may interfere with an agreed exchange, does it follow that the parties may trade? The answer depends on what a moral ban authorizes others to do.

## 1. The question behind the bicycle

Bob's refusal frustrates Alice's plan. Taking the bicycle would frustrate Bob's plan. If the only fact we record is that someone will be disappointed, we cannot distinguish the two outcomes. But Alice can ask without taking, and Bob can refuse without making use of anything Alice produced. The proposed rule gives weight to that difference. Bob need not put up a fight for his refusal to count.

Stefan Molyneux begins one argument for Universally Preferable Behaviour (UPB) with what we do when we correct someone. In offering a correction as *correct*, we treat an accurate answer as preferable to an inaccurate one. He distinguishes a universal standard from a personal preference and argues that a person cannot justly impose the latter on others. In his discussion of murder he separately considers whether the conduct could be morally neutral.[1]

Freedomain's shorter account asks whether everyone could will the behaviour without contradiction. It draws attention to the person on the receiving end of a theft.[2] That observation makes the description of the act crucial. Bob could agree to a ride. He cannot, in the same respect and at the same time, authorize a ride **against his own refusal**. Changing his answer changes the case.

There is still a question about permission. Showing that everyone cannot be *required* to do something leaves open whether anyone *may* do it. A rule that permits either taking or abstaining could point to abstention as an option everyone can accept. That would tell us nothing about its other permission. We therefore examine what would justify allowing the taking itself.

This is our reconstruction. It tests a public rule against an explicit way of comparing alternatives. It does not translate universal preferability into a survey of wants, or assume that every permitted act must please all parties. The argument from correction motivates the inquiry; the Lean proof starts with the conditions below.

## 2. Which cases are at issue?

A **policy** says which interventions it permits. An intervention is **covered** if it invades living tissue, directly disables an ongoing bodily function, or deprives a sole maker of the use of a product under the conditions below. An **independent ground** is a consideration adequate to justify this intervention against this person, apart from the initiator simply wanting to do it. Which considerations qualify is an input. The computer cannot settle that question by inspecting an act's name.

Valid consent requires assent, freedom, information and capacity. Failure of any one is enough to defeat it. The five descriptions in the model are deliberately narrow. They are not offered as statutory definitions.

| Label in this paper | What the case fixes |
| --- | --- |
| Murder | Initiated, premeditated killing without valid consent, outside the defense and emergency contexts. |
| Rape | Initiated sexual contact without valid consent. |
| Child sexual abuse | Sexual contact initiated by an adult with a child. The model expressly denies the child's capacity to authorize that contact, even with apparent assent. |
| Assault | Initiated bodily force without valid consent. |
| Theft | An initiated taking without valid consent that deprives a sole maker of use. The maker used unclaimed inputs; there is no competing agreement, transfer or abandonment. |

The first four examples use the same bodily-interference test. Their descriptions differ, but the policy does not need four separate prohibitions as inputs. The categories can overlap. The property example protects retained use in one production history. It does not assign full title to every possessor or decide a dispute between joint producers.

The formal definitions are in [UPBPaper.lean](UPBPaper.lean#L10-L110). `Audit.realized` in [Check.lean](Check.lean#L57-L66) constructs a possible case for each description. None of the five results succeeds merely because its subject is impossible.

## 3. What turns a refusal into a prohibition?

We keep two premise labels so the argument can be checked against the source.

**A6 — Non-imposition.** If a policy permits a covered intervention without valid consent, there must be an adequate independent ground for it.

**A10 — Absence of grounds in the target cases.** For every realization of any of the five descriptions, the chosen grounds test finds no adequate independent justification.

A6 puts the burden on the intervention, rather than asking the recipient to supply a reason for resisting. It is a necessary condition: it does not say that every intervention with a ground must be permitted. A10 is a stronger claim than saying that a particular excuse fails. It excludes every qualifying ground throughout the specified class. If a reader thinks a case inside that class is justified, the objection goes directly to A10 or to the scope of the description. An absence of information about grounds would not suffice.

### The proof in ordinary language

1. Suppose some policy satisfying A6 permits at least one instance of the taking. Choose that instance.
2. The intervention deprives the maker of use under the stated conditions, and the recipient did not validly consent.
3. By A6, this particular taking has an independent justification.
4. By A10, this very taking has no such justification. The supposition therefore fails.

The proof works with just the part of A10 concerning the description under consideration. For the bodily cases the second step uses bodily interference instead of lost use. In the child case the lack of capacity defeats valid consent even when the record contains assent. The same reasoning then applies.

In Lean, [`one` and `five`](UPBPaper.lean#L131-L151) establish that **no permitted instance exists**, not merely that the act is unnecessary. They apply to every policy satisfying A6. Neither proof calls the rule-level UPB theorem. That distinction matters: finding a rule compatible with a test and deriving the prohibitions from that test alone are different achievements.

## 4. What makes an alternative preferable?

Consider two plans: perform the proposed intervention, or refrain. A plan meets the recipient's constraint if it imposes nothing on that person without adequate grounds. In this model abstention always meets it. An intervention meets it when there is valid consent or an adequate independent ground.

**P4 — Preferability.** We compare plans by the constraints they meet. One is strictly better if it meets every constraint the other meets and at least one more. With one recipient, that gives a particularly simple result:

| Valid consent | Independent ground | Perform | Refrain | Better plan under this comparison |
| --- | --- | --- | --- | --- |
| No | No | Prohibited | Permitted | Refrain |
| No | Yes | Permitted | Permitted | Neither strictly better |
| Yes | Either | Permitted | Permitted | Neither strictly better |

The middle row explains why a justified defense can be permitted without becoming a duty. The last row means Bob may authorize a loan without making Alice take it. Ties concern this comparison only. Alice might have a strong personal reason to ride.

The proposed code permits exactly the plans that meet the constraint. Unlike arbitrary policies satisfying A6, this code treats consent or a ground as sufficient too. [`permission`](UPBPaper.lean#L265-L274) proves that equivalence.

### The rule-level test

We ask whether there exists a standard of acceptable plans with four properties:

- **Feasibility:** Every case has at least one acceptable plan.
- **Uniformity:** Matching questions in like cases get the same permission. In the concrete model we can change names, group labels, a wish or an allegation while leaving the factual record fixed.
- **Preferability:** No accepted plan has a strictly better alternative. Each rejected plan admits a finite sequence of improvements ending in an accepted plan.
- **Accuracy:** Every reported permission has an acceptable instance, and every reported prohibition excludes all such instances.

Here abstention establishes feasibility. The standard reads the facts rather than personal labels, so its verdicts are uniform. Accepted plans already meet every constraint. For a rejected plan, refraining supplies an improvement in one step. The code reports exactly what this standard accepts and gives an answer to every question.

[`upb`](UPBPaper.lean#L276-L299) proves this for **each** grounds test and the comparison generated from that test. [`verdicts`](UPBPaper.lean#L301-L310) adds A10 and proves the five explicit prohibitions for the proposed code. The rule test is a reconstruction of preferability, not a proof that our chosen ranking is the only morally authoritative one.

## 5. Two ways to disagree

Return to Bob's bicycle. Suppose it really would save resources for Alice to take it. Keep that fact, Bob's refusal and the history of production fixed. The following examples are proofs about alternative rules, not endorsements of them.

**Drop A6.** A policy can protect bodies but leave separately stored products unprotected. It can agree there is no ground for the ride and nevertheless allow it. That is [`Audit.dropA6`](Check.lean#L43-L47).

**Drop A10.** Keep A6 and count a resource saving as sufficient grounds for an initiated intervention. The rule now permits the same ride. It remains uniform and passes the rule-level test *with the comparison generated from this new test of grounds*. We have not shown that opposite verdicts pass under one fixed ranking. That is [`Audit.dropA10`](Check.lean#L49-L55).

A positive example checks that the premises can hold together. A narrow test accepts a defensive response that stops a current attack, and rejects resource saving as a justification for an initiated taking. The code prohibits the taking, permits a voluntary transfer and allows either defending or refraining in the stipulated defense case. See [`Audit.controls`](Check.lean#L17-L41).

These examples show why neither premise can simply be deleted from the five-case theorem while keeping the definitions fixed. They leave open whether a different argument can justify either premise from more basic commitments.

## 6. From protecting a choice to permitting it

Suppose Bob agrees to sell Alice the bicycle. Carol dislikes the sale. May Carol stop it? And may Bob and Alice trade? These questions concern different people's acts. The distinction parallels the difference between a liberty and a claim against another person in the analysis of rights discussed by Leif Wenar and Rowan Cruft.[5]

[Appendix.lean](Appendix.lean) uses the same general rule test in a **separate model**. It treats peaceful use, refusal, gifts, agreed trade, keeping a promise, voluntary association, leaving and abstaining as non-impositions. It treats attack, unauthorized taking, forced labour, deceptive taking and coercion as impositions without independent grounds. These classifications are inputs, not additional deductions from the five case descriptions. For example, no general test of deception or duty to keep every promise follows from these labels.

The general result, [`P4Standard.ban_iff`](Appendix.lean#L52-L72), assumes that like cases have matching alternatives and each case has a compliant plan. An act is excluded by every feasible, uniform standard respecting non-imposition **if and only if every way to perform it violates the constraint**. Why both ways? If even one compliant performance exists, the standard accepting all compliant plans supplies a counterexample to a necessary ban. If every performance fails, no compliant standard can grant one. A compliant alternative then avoids the act and strictly improves on every violation. The rule reporting these necessary prohibitions can remain silent on other questions.

In the exchange model, an intervention stopping peaceful conduct lacks grounds. [`Exchange.negatives`](Appendix.lean#L249-L261) therefore excludes both the listed intrusions and interference with each peaceful choice. That answers the question about Carol. It does not yet answer the question about the traders. [`Exchange.narrow_test`](Appendix.lean#L302-L330) exhibits a policy that allows gifts and refusals but disallows trade and offers no permission to stop it. It respects non-imposition, yet fails the stronger rule-level test for this comparison.

Now add two requirements: each question gets a determinate answer, and every ban must authorize a targeted intervention against each instance of the banned conduct. If trade were banned, someone could legitimately stop this trade. But every such intervention in the model lacks grounds. The ban therefore fails, and the determinate answer is permission.

The same model assigns a ground to the specified response to an ungrounded intrusion, and none to interference with that justified response. [`Synthesis.with_enforcement`](Appendix.lean#L341-L361) gives the peaceful options and the specified responses as permissions with alternatives. It does not tell anyone how they must respond. This distinction reflects Molyneux's discussion of self-defense.[1] The extra premise does substantial work: in this model, for a complete standard respecting non-imposition, enforceability is equivalent to granting every permission available under an eligible standard (`Exchange.exact_cost`).

## 7. A different route to the bicycle

Molyneux's stolen-lighter example distinguishes having physical control from having legitimate title. Otherwise recovering one's own lighter would count as a second theft.[1] Morgan Thomas makes that distinction explicit in his Lean reconstruction. His jurisdiction route uses first possession and authorized transfer to establish title, then reasons about conflicting actions, owners' standing and enforcement.[3][4]

In Thomas's `no_take_from_owner`, the holder has jurisdiction and may defend the resource. Outside an agreed contest, the permission to defend and the conflicting permission to take cannot both stand. The proof rules out the taking. It uses **permission** to defend, not actual resistance.[4]

Our proof does not first establish that defensive permission. It takes a narrower claim about the maker's retained use and asks what could justify overriding refusal. The difference is visible if Alice buys the bicycle and a third party later takes it from her. Thomas's account has a mechanism for tracing transferred title. The sole-maker case here cannot protect Alice as a purchaser by the same reasoning alone. A comparison of approaches should include that cost as well as the smaller set of questions needed for Bob's original case.

## 8. Conclusion

The bicycle case locates a disagreement that an appeal to consistency can hide. Two people may agree about who made the bicycle, whether Bob refused and whether Alice would save resources. They may even agree that the same rule should apply whoever occupies either role. They can still disagree about whether the saving authorizes the taking.

The formal result tells us where to press that disagreement. A defense of the five prohibitions must explain why these interventions need justification and why no competing ground suffices in the specified cases. A defense of the wider liberties must also explain what a ban commits its advocate to permitting. Lean checks the consequences of those answers. The philosophical work is to defend them.

## Reproducibility

The [README](README.md) gives the commands. [Check.lean](Check.lean) and [CheckAppendix.lean](CheckAppendix.lean) print theorem statements and axiom dependencies. Read the hypotheses in each statement even when the dependency list is empty. The appendix imports the core; the core never imports the appendix.

## Sources

[1] https://freedomain.com/freedomain_books/universally-preferable-behaviour-a-rational-proof-of-secular-ethics/full-text — Stefan Molyneux. Universally Preferable Behaviour: A Rational Proof of Secular Ethics. See “Premise 4: Correction Requires Universal Preferences,” the murder test, “Testing ‘Theft’,” and “Self-Defense.”
[2] https://freedomain.com/universally-preferable-behavior-the-core-logic — Freedomain. Universally Preferable Behavior: The Core Logic.
[3] https://raw.githubusercontent.com/morganthomas/upb-fixed/dcd00d649f7e7ddd7cd003bcc18d3f3f512758f6/Limitations.md — Morgan Thomas. Known Limitations of the Jurisdiction-Route Formalization. Revision dcd00d6.
[4] https://raw.githubusercontent.com/morganthomas/upb-fixed/dcd00d649f7e7ddd7cd003bcc18d3f3f512758f6/UPBJurisdiction.lean — Morgan Thomas. UPBJurisdiction.lean. Revision dcd00d6, especially JurisdictionUPB and no_take_from_owner.
[5] https://plato.stanford.edu/entries/rights — Leif Wenar and Rowan Cruft. “Rights.” Stanford Encyclopedia of Philosophy, 2025 revision. See the discussion of privileges and claims.
