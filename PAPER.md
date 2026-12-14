# Universally Preferable Behaviour: The Unlocked Bicycle

**npowell88 · Working paper 0.7 · A reconstruction in Lean 4**

## Abstract

**Universally Preferable Behaviour (UPB)** is Stefan Molyneux’s attempt to establish moral rules by reason. In *Universally Preferable Behaviour: A Rational Proof of Secular Ethics*, he uses “universally preferable” to mean “objectively required.” The question is what everyone ought to do, even when someone wants to do the opposite.[1] In *Essential Philosophy*, he gives a simple example. If I put five dollars in your hand because I want you to have it, I cannot then accuse you of stealing it.[5]

Under the assumptions set out below, this reconstruction of UPB proves five duties: **do not murder, rape, sexually abuse a child, assault or steal.** It also explains why the owner of an unlocked bicycle need not stay awake to keep a refusal in force. Two rules can apply equally to everyone and still disagree about whether someone may ride away with it. The proof identifies the premise that decides between them: must the rule answer to the owner’s refusal even when it grants everyone the same liberty?

## What the rules protect

Imagine telling a neighbor, “Please leave my bicycle where it is. I need it tonight.” You leave it unlocked and go to sleep. When you wake up, the bicycle is gone. Your neighbor offers a defense:

> I followed a rule I’d accept for myself. Anyone may use any unlocked bicycle, including mine.

What would you say? Your neighbor has already agreed to trade places. If you still think the taking was wrong, what more do you want a moral rule to respect?

The answer proposed here is that **your refusal must count in the very encounter in which someone proposes to override it**. You can have a say in what happens to your bicycle without having to win a race to the rack. And if you have a say about your bicycle, consider what is at stake when the decision concerns your body.

The five rules have precise meanings in this paper. They concern interventions someone initiates, as distinct from a qualifying defense or an emergency.

- **Murder:** do not carry out a premeditated killing without the person’s valid consent.
- **Rape:** do not initiate sexual contact without the other person’s valid consent.
- **Child sexual abuse:** an adult must not initiate sexual contact with a child. A child lacks the capacity to authorize that contact, whatever the appearance of assent.
- **Assault:** do not initiate bodily force against someone without valid consent.
- **Theft:** do not take another person’s property without valid consent in the circumstances studied here. The bicycle belongs to its maker, who has kept it for use and given no one else a competing claim.

The same reasoning reaches forced labour, coercion, deceptive taking and certain efforts to stop peaceful choices (§3). There is a difference between declining to buy your bicycle and preventing two willing people from completing the sale. The argument against interference gives you no duty to sell.

What makes these rules *preferable*? In the version of UPB we test in §5, refraining ranks above proceeding whenever an initiated act lacks valid authorization. We prove that a rule using this priority can prohibit all five acts while still letting an owner choose whether to lend a bicycle. Why give that priority to authorization? That is the moral question behind the proof.

## Why formalize a moral argument?

Suppose we show that the command **“Everyone must steal”** is impossible to follow. Have we proved **“No one may steal”**? The neighbor has a ready answer: “I never said I had to take it. I said I could.” An argument against a command can leave a permission untouched.

A formal proof makes us write down the difference. Lean 4, a computer program that checks deductions, lets us ask whether a rule can treat like cases alike, leave everyone a way to comply and still permit the ride. It can. In §2 we give such a rule and let readers check it for themselves. That result tells us where an argument for the prohibition needs more work.

We can also run the argument backwards. Does a proposed principle explain a prohibition using a weaker idea, or does it say just as much as the prohibition in different words? For the bicycle argument, the requirement that both parties could will the act turns out to be exactly as strong as a ban on imposing the specified losses over settled opposition (§1.3). A reader who doubts the principle now knows exactly what to challenge. Checking a deduction cannot decide whether to accept its starting point.

## What we assume

The labels A1–A7 are ours. They distinguish the rules of reasoning, the facts we hold fixed and the moral claims a reader might dispute. They are not seven premises that every proof needs.

**A1. Consistency.** A rule cannot both permit and forbid the very same act, at the same time, in the same circumstances and in the same respect. We use this principle whenever we reason by contradiction.

**A2. Universality.** If two people exchange places and all the relevant facts go with the roles, the verdict must stay the same. This is a test of a general moral rule. We can examine a single taking without first proving anything about every other person.

**A3. Both must be able to will the same act.** Suppose someone initiates an act that removes an option from a person entitled to a say about it. Permission requires at least one way for both people to will that very act together, keeping the affected person’s settled answer fixed. Being willing to lend the bicycle tomorrow cannot answer the question about tonight. If the owner really is undecided, a yes remains possible. That is different from having said yes.

**A4. There must be a way to comply.** For each choice under review, the rule must permit at least one course of action. We divide the possibilities into doing this act and refraining from it. This assumption matters when we say what someone *must* do, beyond identifying what they *may not* do.

**A5. Standing.** A person has a say about what happens to their body and their legitimately held property. Having a say does not mean having the only say. We take the owner’s identity as given; we do not settle how someone first acquires title.

**A6. Initiating and defending are different.** We must identify who starts the interference and who is responding to it. The restrictions on initiations do not automatically apply to a qualifying defense. The examples supply that classification. Calling a response defensive does not establish that it qualifies.

**A7. Valid authorization.** A rule may permit an initiated intervention only if both parties could validly authorize that very intervention together, with the affected person’s actual decision held fixed. For a decision to count, the person must agree, be free to refuse, have the relevant information and have the capacity to decide. In this model, all four together suffice for a valid decision. A valid decision alone does not make every act permissible.

**Which assumptions do we need when?** A3 can rule out both an opposed taking and an opposed premeditated killing. The loss is different in each case. Without the taking, the owner could still use the bicycle. Without the killing, the victim would still be alive. But a person can fail to give valid consent without ever saying no. A7 reaches those cases too. The five-duty proof uses A7 and A4 with the facts of each case; it does not first assume that every absence of consent is a refusal.

## What would we have to accept instead?

Consider each assumption in the argument that uses it. Sometimes the alternative contradicts itself. Sometimes it makes perfectly good logical sense and asks us to live with a striking result. The examples below distinguish what a denial commits us to from one way a rival rule could work.

### A1. Can the very same ride be both permitted and forbidden?

At the end of a hearing, the judge says, “Alice had permission to make that trip. Alice did not have permission to make that trip.” You ask whether the loan expired halfway through, or whether the judge is comparing two different rules. Neither, says the judge. One rule, one trip, one verdict. Accepting both answers means accepting a contradiction. A rule that lets Alice choose either riding or staying home says something quite different.

### A2. Would changing the names change the verdict?

Two neighbors each make a bicycle. Each refuses the other a loan. In otherwise identical circumstances Alice may take Bob’s bicycle, but Bob may not take Alice’s. Why? “Because she’s Alice.” Abandon universality and at least one verdict can turn on who gets to be Alice. A prior promise to Alice would be an explanation, but it would also change the example.

### A3. Is an equal chance to impose enough?

At eight o’clock Alice wants to ride away on Bob’s bicycle. Bob needs it to get to work. “No,” he says. “Leave it here.” Alice replies, “But I’d let you take mine.”

Ask them both **the same question at the same time**: “Do you want Alice to ride away on Bob’s bicycle now?” Alice says yes. Bob says no. Whether Bob might want to ride Alice’s bicycle tomorrow answers a different question.

Could we get two yeses? Certainly. Suppose Bob freely agrees to lend Alice the bicycle for the ride. She can wheel the same bicycle out of the same gate at eight o’clock. But now we have a loan. As Molyneux points out, the owner’s opposition is what distinguishes the theft in this example from a voluntary transfer.[5] **We made agreement possible by changing the very fact we were asked to preserve.**

Now turn the question around. If Alice leaves the bicycle alone, does everyone get what they want? No. Alice still wants the ride. **A conflict of preferences tells us that someone will be disappointed either way. It does not tell us who ought to yield.**

A3 asks a narrower question. If Alice walks away, she misses a ride she wanted. If she takes the bicycle, she removes Bob’s option of riding it to work. Bob has standing over its use. A3 therefore tests permission for the taking. It does not require Alice to like the alternative.

A critic can accept the whole description and still reject A3: “I agree that Bob says no. I deny that Alice needs a possible yes.” The critic need not call a loan a theft. What the critic must accept is at least one case in which a rule permits someone to take away another person’s option even though the two cannot will that act together. What justifies giving Alice’s wish priority over Bob’s refusal here? Offering Bob a turn tomorrow leaves that question unanswered.

### A4. What should Alice have done?

“Taking the bicycle was forbidden.” Alice asks, “Then should I have left it alone?” “That too was forbidden.” She suggests asking again, walking home or waiting until morning. All three count as refraining from this taking. If neither taking nor refraining is allowed, even perfect knowledge and good will cannot help her comply. Someone who accepts genuine moral dilemmas might allow such a case. What would make an ordinary decision about borrowing a bicycle such a dilemma?

### A5. Whom did we forget to ask?

A committee votes unanimously to lend Bob’s bicycle. Nobody asks Bob. When he objects, the chair explains, “We didn’t weigh your answer and decide other claims were stronger. We never counted your answer at all.” Now imagine the same committee choosing a volunteer for a medical demonstration and treating the volunteer’s refusal as irrelevant. If the person whose bicycle or body is at stake has no standing, the committee can claim it consulted everyone whose answer counts. Disputing whether Bob actually owns the bicycle is a different objection.

### A6. Can an aggressor veto a defense?

Alice grabs Bob’s arm. Bob pulls free. Alice objects that he has deprived her of the option of continuing to hold him. If we count her continued grip as an option protected by A3 and treat pulling free as a new initiation, Alice can use her objection to rule out Bob’s escape. A theory that draws no distinction here needs some other reason why the person who starts the restraint cannot insist that it continue. Distinguishing a defense leaves room for Bob to pull free without requiring him to resist.

### A7. When would a yes be enough?

Imagine a form with a single box marked *Agreed*. What could that box conceal?

- **Assent:** Bob reads the loan terms, understands them and is free to choose. He never agrees. Can Alice fill in the box because he could have said yes?
- **Freedom:** Bob signs only because Alice threatens him. Does obtaining the signature cure the threat?
- **Information:** Alice tells Bob he is signing a repair receipt. The document purports to transfer ownership. Did his signature authorize a gift?
- **Capacity:** An adult appeals to a child’s apparent agreement to sexual contact. Can that appearance supply the capacity the child lacks?

Dropping a safeguard leaves the corresponding gap unless we replace it. There is also a deeper objection: someone might keep all four conditions for *consent* but deny that *permission* requires it. Such a rule must allow at least one initiation without valid authorization. It need not allow every example above. The question for that rule is which exception it defends, and why.

We can now test the simplest case. Nobody is confused about the owner, nobody claims an emergency, and nobody has to guess what the owner wanted. Does Bob really have to lock his bicycle to keep his no in force?

## 1. The difference between asking and imposing

Bob leaves his bicycle unlocked and goes to sleep. He wants it left where it is for his own use. Alice knows this. She rides away without asking. Bob has done nothing: he has neither surrendered the bicycle nor tried to stop her. Yet something has changed for him. If he goes outside now, the bicycle is gone.

### 1.1. What changed for Bob?

Compare the same point in time in two histories. In one, Alice leaves the bicycle alone. In the other, she rides away. Only in the first is it still there for Bob. We call this difference a **loss of an option**. A lock changes how easy it is to cause the loss. It does not tell us what Bob authorized. We assume a standing objection to this use; we do not infer it from sleep, silence or a missing lock.

This example isolates the distinction between imposing an outcome and demanding performance. Alice can bring about the former without asking Bob to do anything. Compare a case in which someone does ask.

Alice wants company over ice cream. Bob declines. Alice can still eat her serving. What she loses is Bob’s company. Now suppose Alice makes Bob participate anyway. The two events frustrate a wish in each direction, but only the second changes what Bob does against his refusal.

The difference can be described without deciding whose wish matters more. Remove Bob’s refusal from the first story and ask whether Alice can eat her own serving. She can do so either way. Remove Alice’s compulsion from the second story and ask whether Bob participates. In this example the answer changes. The [ice cream test](experiments/Pursuit.lean) records exactly those facts. If Bob had also taken Alice’s serving away, we would have a different case.

This leaves a moral question. Does a rule that permits Alice to ask have to forbid her to compel? A rule can grant the first permission without granting the second. That proves the two permissions are distinct. It does not yet tell us which rules to accept.

In “Premise 4: Correction Requires Universal Preferences,” Molyneux argues that correcting someone presupposes that correcting the error would be preferable.[1] When discussing personal preferences, he argues that they cannot justly be imposed. In his murder test he addresses moral neutrality separately from moral goodness.[1] That separation matters: showing that nobody must do something still leaves open whether anyone may do it.

The distinction between wanting a thing and being entitled to impose it motivates the following reconstruction. We separate a test of the particular act from a test of the rule that permits it. Neither is a quotation from Molyneux.

### 1.2. The direct proof

Molyneux describes the conflict this way: “Stealing occurs when the desire for property is oppositional – when the thief wants the object, and the owner wants to retain it.”[5] He also argues that personal preferences cannot justly be imposed.[1] Here is one precise way to read the argument. It focuses on who is affected by **the same exercise of a permission**.

> **The moral premise (`Test`).** When someone initiates an intervention that removes an option from the person with standing over it, permission to intervene requires at least one way for both parties to will that very intervention together, holding the affected person’s settled position fixed.

**Whose say counts?** We assume that people have a say in what happens to their bodies and to property they legitimately own. We call this *standing*. Bob’s standing makes his answer relevant. It does not mean that only Bob has standing, or that his answer alone settles every question about the bicycle. In the case before us, it is the moral premise above that makes his settled objection decisive.

**Why accept that premise?** Suppose Alice’s only reason for taking the bicycle is that she wants to ride it. Bob wants to keep it available. Why should Alice’s wish authorize her to settle the matter for both of them? We regard giving her that priority merely because she acts first as an arbitrary inequality in moral standing. If Alice refrains, she goes without the ride she wanted. If she takes the bicycle, she removes an option Bob already had. That difference is why we ask whether both can will the taking itself.

A critic might reply that anyone may take an unlocked bicycle and anyone may stop a taking. That rule gives Alice and Bob the same liberties when they exchange places. Our objection concerns what happens **within this one encounter**. We take equal standing to require more than giving everyone a turn at imposing a preference. This is our reason for proposing the test, not a deduction from the fact that the same rule applies to everyone.

Why hold Bob’s position fixed? If the only defense of Monday’s taking is that Bob could agree on Tuesday, the defense establishes at most the possibility of a loan. The act we need to justify is taking the bicycle while his objection stands. Why restrict the premise to initiations? Applied to every frustrated wish, it would give an aggressor a veto over a defense. Whether the act is an initiation and whose option is at stake are facts the application must supply.

**What can we prove before choosing a moral rule?** At eight o’clock Alice wants to ride and Bob wants the bicycle left where it is. There is no outcome that gives both their first choice. Nor could they both will *this taking* while Bob’s refusal stands. These are different claims. The first compares two people’s present wishes. The second asks whether even a possible agreement to the taking could preserve Bob’s answer. Neither claim yet says what Alice may do.

Here is the [proof in four steps](slim/Imposition.lean):

1. **Establish the intermediate result.** Keep Bob’s settled no fixed. If both parties willed this taking, Bob would will it. His answer to the same question would have to be both yes and no. So they cannot jointly will this taking (`no_share`). This step mentions no moral rule.
2. **Identify the act to which A3 applies.** Bob owns the bicycle and has standing over its use (A5). Alice initiates the taking (A6). At five past eight, Bob could use the bicycle if Alice left it there and could not if she rode away with it. The taking removes an option. Alice merely asking would not.
3. **Test permission.** Suppose Alice may take it. A3 (`Test`) then requires precisely the possibility of joint willing that step 1 ruled out. So the rule cannot permit the taking (`exclude_of_no_share`). This is the first moral verdict in the proof.
4. **Establish the duty.** A4 requires at least one permitted choice. Since the choices are taking and refraining, only refraining remains, and it must be permitted (`duty_of_exclusion`).

**Could someone accept step 1 and still permit the ride?** Yes. The [same-ride check](checks/ImpositionAudit.lean) (`same_ride`) holds the encounter fixed and compares two rules. The reciprocal rule of §6.8 lets Alice take the bicycle or leave it. It fails A3. The rule of §5 satisfies A3 and permits only leaving it. The disagreement is about what a permission must respect, not about whether Bob said no.

The combined results (`exclude` and `duty`) require no obligation for Bob to surrender, no obligation for Alice to exercise a permission and no premise about preserving agency or practical means. Bob need not resist.

### 1.3. What does this settle?

Consider the objection **B**: “I may take your bicycle although you owe me nothing.” The answer under `Test` is no. Keeping Bob’s duties out of the claim does not change the exercise of Alice’s permission. [The audit](checks/ImpositionAudit.lean) checks the completed taking under the reciprocal rule of §6.8, where both keeping and taking are optional. That rule fails `Test` (`reciprocal`). The proof does not presume it requires Bob’s cooperation.

The reverse direction matters. The model lets the prospective actor choose to act. The other person can be in favour, opposed, or unsettled. Only settled opposition prevents a shared willing profile (`share_iff`). Consequently, requiring `Test` is **equivalent** to forbidding all initiated losses of the specified kind over settled opposition (`price`). The contradiction in step 1 establishes an impossibility. A3 gives that impossibility its moral significance in step 3. Calling the latter a test of universality does not establish its authority.

A weaker claim says that Alice’s wish alone cannot create permission. Remove the wish and keep the rest of the facts fixed. If a rule already allowed the taking for another reason, it can still pass that weaker test. Section 2 supplies a concrete example (`rival_case`).

### 1.4. Which cases change the answer?

- **Unlocked bicycle.** `unlocked` allows the rule to read the lock, wakefulness, request and resistance facts. With standing opposition and a removal, no combination of the last three rescues the grant. `sleeping` checks the case with no request or resistance. A failed attempt that leaves access intact is not covered by this loss test.
- **Agreed loan or mere request.** The loan can remove access for the same period, but Bob agrees. Merely asking leaves access unchanged. Neither fails this test. Passing a necessary test does not by itself confer permission.
- **No settled position.** A possible yes is not actual consent. `limits` gives a rule that passes this test but allows a taking in the unsettled case. Sections 3–4 use a stronger standard.
- **Defense.** A qualifying response can frustrate the would-be taker. It is not an initiation in this example. `witness` checks one complete rule that allows both defense and abstention, and both an agreed loan and abstention. The rule supplies those permissions; the argument does not settle which responses qualify.
- **Opposed killing.** Replace the bicycle comparison with continued life at a fixed time if the actor refrains and its loss if the actor proceeds. With initiation and settled opposition given, `both` proves the two duties together. It does not infer a person’s will from a lack of consent, or classify emergency cases.

The rest of the paper tests alternatives. Sections 2–5 compare impartiality, opposition and valid authorization. Section 6 examines classification and enforcement. The latter are alternative arguments, not missing steps in the proof above.

## 2. A rule that treats everyone alike

Return to the bicycle. Assume Bob made it from previously unclaimed materials, kept it, and has neither transferred it nor made an agreement giving Alice use of it. Taking it would deprive him of its use. For the sake of the example, grant Alice her strongest factual point: taking it would save resources.

Consider a rule that ordinarily requires authorization for initiating an intervention but makes an exception for taking property when doing so saves resources. Apply the exception to anyone in Alice’s circumstances. If Alice had made the bicycle and Bob wanted to take it, the rule would give Bob the same answer.

Lean verifies three facts about [this rival](proof/Audit.lean#L68): it treats like cases alike, always leaves a permitted option, and permits both taking and refraining in this example. The rule even leaves a permitted option that passes the authorization test: Alice can refrain.

The difference between **one** and **every** is decisive. Finding one acceptable option tells us something about Alice’s menu of choices. It does not vindicate the other choices on the menu. To assess the permission to take, we must examine taking itself. A reason to endorse that stronger test might be that each permission purports to justify a particular choice. A critic can agree with that observation and still ask why justification must take the form of authorization by the recipient.

## 3. What the five descriptions mean

The [model](proof/Frame.lean) has two roles: initiator and recipient. It distinguishes initiation, defense and emergency. In a given case the initiator can perform the specified act or refrain. Valid authorization requires assent, freedom, information and capacity. Someone can appear to agree without meeting all four conditions.

The five descriptions have deliberately narrow meanings. The familiar names below are labels for inputs, not moral verdicts built into the input data.

- **Murder:** initiated premeditated killing without valid consent.
- **Rape:** initiated sexual contact without valid consent.
- **Child sexual abuse:** sexual contact initiated by an adult with a child. The model explicitly rules out the relevant capacity to consent, even if apparent assent is present.
- **Assault:** initiated bodily force without valid consent.
- **Theft:** initiated taking of another’s property without valid consent, interpreted here as the retained-use bicycle case above.

Four descriptions specify absence of valid consent. The fifth reaches that result through the capacity condition. Neither route requires evidence of physical resistance. [The examples](proof/Audit.lean#L43) show that all five descriptions have instances and that checking assent alone changes the child case.

Who has standing to authorize use of the bicycle is a separate question. The code records that it is another’s property; it does not reconstruct title from raw materials or adjudicate competing claims. Morgan Thomas’s jurisdiction approach explicitly addresses title, owner standing and enforcement in its account of the premises.[2] Its [Lean development](https://github.com/morganthomas/upb-fixed/tree/dcd00d649f7e7ddd7cd003bcc18d3f3f512758f6) includes a result about taking from an owner.[3] Our example starts after assigning that standing. A reader disputing Bob’s title can therefore identify precisely where the disagreement enters.

### Extending the list: what exactly is being prohibited?

Suppose Bob offers to give Alice the bicycle. Carol steps in to stop him. Bob’s consent to the gift is not consent to Carol’s interference. Conversely, if Bob declines to give it away, Alice cannot count her own willingness to receive it as his agreement. The same question applies to both cases: **which act is under review, and whose decision about that act is being overridden?**

The [standalone proof](slim/Prohibitions.lean) applies one test to the original five and the following cases from our [earlier exchange model](archive/0.1/Appendix.lean). Attack and unauthorized taking correspond here to assault and theft. The names overlap; we do not count them twice.

- **Forced labour and coercion:** the affected person is not free to decide. Apparent agreement does not supply the missing freedom.
- **Deceptive taking:** the deception leaves the holder uninformed about the transfer. A lie unrelated to the decision is not enough for this application.
- **Interference with peaceful choices:** the affected person has not assented to a new intervention stopping their own use of property, refusal, gift, agreed trade, performance of a promise, voluntary association, departure or abstention. Declining to trade is different from stopping two willing people from trading. The result does not require anyone to make a gift or keep every promise.
- **Interference with a qualifying defense:** for each of the five earlier intrusion types, the proof covers a further intervention against the defender when that intervention is itself an initiation and the defender does not assent. It does not establish that every such intervention is an initiation. In particular, a claim of self-defense does not settle whether the response qualifies.

These are factual conditions on applications, not conclusions inferred from the names. The earlier model used an independent-grounds test and a separate treatment of enforcement. The [comparison proof](checks/Replay.lean) checks every entry in its lists against the new conditional theorem; it does not identify the two models. Unlike the old exchange argument, the short proof by itself gives no positive permission to trade or to defend. One way to see why: a rule permitting only abstention would satisfy both hypotheses below.

## 4. The proof and the price of its premise

Suppose Bob refuses the loan on Monday and agrees on Tuesday. Tuesday’s agreement might justify Tuesday’s loan. It cannot serve as Bob’s authorization for Monday’s taking. Similarly, a world in which Alice agrees to an act and another in which Bob agrees do not give us one world in which both agree to it.

Our **same-act test** asks whether one realization of the specified act could have valid decisions from both roles, without changing the recipient’s actual decision. We allow the initiator to choose the act. We do not replace Bob’s decision, the act, or the option under review.

The [five-duty theorem](proof/Direct.lean#L79) has two explicit hypotheses about the rule:

1. **A permitted alternative exists (`Live`).** In every case the rule permits at least one of the two plans.
2. **Permission requires joint authorization (`Covers`).** If the rule permits performing an initiated intervention, that intervention must pass the same-act test.

Here is the argument for the bicycle. Suppose the rule permits taking. By the second hypothesis there must be one realization of that taking in which both parties validly authorize it. But Bob’s lack of valid authorization is a fact of this very case. The supposed realization both has and lacks his valid authorization. So the rule cannot permit taking. By the first hypothesis at least one plan is permitted. With only two plans, refraining must be permitted and is the only permitted choice.

[The structural proof](proof/Direct.lean#L35) repeats this reasoning for the four descriptions specifying nonauthorization and handles the fifth by the capacity restriction. [Excluding permission](proof/Direct.lean#L67) needs the second hypothesis. [Obtaining the duty to refrain](proof/Direct.lean#L57) uses the first as well. If a third option existed, excluding one would no longer select a unique remaining plan.

### Have we derived the authority of consent?

There is a useful reverse check. If joint authorization is possible, the recipient’s fixed decision must be valid. Conversely, if that decision is valid, keep it and supply a willing, informed, free and capable initiator. The model places no further obstacle in the initiator’s way. That constructs the required joint realization.

Consequently, [the two conditions are equivalent](proof/Audit.lean#L27):

> Every permitted initiation passes the same-act test **if and only if** every permitted initiation has valid recipient consent.

This equivalence is the main limit on the argument. Consent is a necessary condition here, not a sufficient reason to permit anything anyone agrees to. The premise is stronger than using refusal to break a tie between otherwise equal alternatives. It excludes the bicycle taking even when we grant the resource saving. A proof that used it as a tie-breaker alone would need to establish a tie in the first place.

The proof needs no premise about preserving agency, practical means or overall happiness. Nor does it need a separate assertion that each target lacks any independent justification. The general consent requirement does the moral work instead. The reverse check makes that commitment visible.

## 5. What preferability adds

One way to interpret correction is to ask of every rejected plan: what should the person do instead, and why? Our [rule-level reconstruction](proof/Frame.lean) requires a permitted plan in each case, the same verdict in like cases, no strictly better alternative to an accepted plan, and a finite sequence of improvements from each rejected plan to an accepted one. Public answers must agree with those choices. This formalizes a way of testing a proposed comparison. It does not select which considerations count as improvements.

For a concrete comparison, rank plans that pass the test above those that fail. Refraining passes. In the bicycle dispute, taking fails. The [complete rule](proof/Direct.lean#L181) built from that comparison answers every permission question and excludes all five target acts. The [controls](proof/Audit.lean#L54) allow both proceeding and refraining in an agreed transfer. They also allow either choice in a modeled defensive response, despite the attacker’s opposition. This is consistent with Molyneux’s distinction between permitting self-defense and requiring it.[1] The model assigns the defensive context; it does not decide which real responses qualify or settle emergencies.

What if we choose another comparison? The resource-saving exception fails the original ranking but [passes a changed ranking](proof/Audit.lean#L90). Holding the comparison fixed, [opposite verdicts cannot both pass](experiments/Verdict.lean). There is no inconsistency here. The dispute concerns what makes one plan preferable. The more general [priority result](proof/Direct.lean#L133) identifies a sufficient answer: whenever an initiation fails joint authorization, refraining must strictly outrank it. That priority is a premise of the result.

## 6. Can everyone be permitted to steal?

### 6.1. Can everyone be required to steal?

Bob owns a lighter. Doug takes it over Bob’s objection. Molyneux asks whether both men could be doing what is right if each had to steal this lighter at that moment.[1] Doug can take another person’s property. Bob cannot steal his own property. This refutes the command for **both people, one object, one occasion**. It does not refute the prediction that each might steal a different object some day.

Now Bob takes it back. Is this a second theft? Molyneux distinguishes recovering the lighter from stealing it.[1] Our [lighter model](slim/Book.lean) records who holds the lighter separately from who owns it. `recovery` checks both possibilities: if Bob kept title, the return is not theft; if title passed to Doug, the same physical return against Doug’s will counts as theft. We supply the title in each case. Doug’s possession alone decides neither question.

For murder, Molyneux also considers a person alone on an island.[1] An unconditional duty to murder would require even that person to have another victim. `island` proves that a one-person population fails this test. This avoids speculation about whether two deaths can occur simultaneously. Neither example addresses a duty restricted to eligible people when an opportunity arises. Applying these examples to the whole category of moral goodness requires the **unconditional** reading of that category.

### 6.2. Does the thief affirm and deny property rights?

Molyneux argues that a thief who justifies taking by denying property rights cannot then invoke those rights to keep what he took.[1] Suppose Doug says, “My desire to keep the lighter gives me a right to exclude you, but yours gave you no such right.” If the grounds really are identical, the theory grants Doug a right, extends it to Bob by equal treatment, and denies it to Bob. `property_conflict` proves this contradiction. Equal treatment of like claims does not mean the two men have identical titles.

There is a second contradiction. A rule cannot both let every nonholder take the lighter and protect Doug against Bob taking it back. `no_protected_access` proves that much. But Doug might want the lighter without claiming protection. The [open-access example](checks/BookAudit.lean) lets Doug take it and Bob recover it. Neither is guaranteed continued possession. This rule permits every theft in the lighter model, even though both people cannot steal simultaneously. It denies the premise that permission to take gives the taker a protected right to retain. That is a dispute about what a justification commits Doug to, not about how strongly he wants the lighter.

### 6.3. Why rejecting a command is only the first step

Molyneux distinguishes seven categories: good, aesthetically positive, personally positive, neutral, personally negative, aesthetically negative and evil.[1] In the first test, subsection 3, he expressly rejects **may** as well as **must** for forcibly imposing personal preferences, appealing to the absolute character of moral rules.[1] In the murder test he separately excludes neutrality because the act is inflicted on someone else.[1]

Our [classification proof](slim/Book.lean) keeps all seven names but asks only what a person may do. We read good as requiring performance, evil as requiring abstention, and the other five as leaving both choices open in the moral sense. Those choices need not be equally polite or equally attractive. Each case must receive a classification that agrees with the permissions. A rule that simply stays silent has not supplied one.

### 6.4. Where “may” is excluded

The reconstruction puts two restrictions on classification:

1. **Good:** the unconditional demand must pass its feasibility test. The lighter and the island eliminate this answer for the two commands above.
2. **The five middle answers:** an initiation that imposes a choice on another person cannot fall into any of them. Excluding just the category called “neutral” would leave four alternatives.

`from_absolute` spells out one way to defend the second restriction. Suppose permitting an imposed initiation counts as justifying its enforcement. Suppose further that such justified enforcement must be obligatory for the initiator, not optional. Then the five middle answers all fail: each would still let the initiator refrain. These are our explicit assumptions, not a quotation or a derivation from impartiality. In particular, an absolute rule **permitting** an action in every like case need not **require** anyone to perform it. We do not apply this argument to defensive responses.

For an act that fails the first test and counts as an imposition, only prohibition remains. `theft_and_murder` proves the duty to refrain in every corresponding case of Section 3, given those classifications and imposition facts. The permission to refrain comes from the surviving classification itself. This proof does not use Section 4’s `Covers`, the property argument, or a ranking of plans.

### 6.5. The reciprocal-permission objection

Suppose we try to replace the consent requirement with an argument about conflicting preferences. The distinction between a liberty and a claim helps here. A liberty to act does not, just by itself, give its holder a claim that someone else must cooperate. Wenar and Cruft explain the difference in their discussion of rights.[4]

Imagine a switch with two mutually exclusive settings. Alice and Bob each want a different setting and have refused the other’s setting. A single press installs the operator’s choice. Simultaneous presses cancel. Suppose either person is allowed to install their setting, neither is owed success, and both can abstain.

If both are **owed** their outcome, there is no way to meet both demands. If either **may** succeed, Alice’s lone press is one permitted outcome and Bob’s lone press is another. They need not occur together. The [reciprocal rule](experiments/Verdict.lean) permits completed overrides, not merely failed attempts. It passes the weaker tests under its own comparison while failing the requirement on every permitted act. The switch tests that inference; it does not equate a contested device with a person’s body.

Two further checks clarify what the objection establishes:

- [Pursuing a preference](experiments/Pursuit.lean) need not include permission to impose it. If personal preferences are non-enforceable, one cannot cite the preference itself as an enforcement license. Excluding that reason does not exclude every possible permission.
- [Resistance](experiments/Refusal.lean) can be available without protecting bare refusal. Consider a rule that permits an override only if the recipient could have prevented it. Someone unable to resist is protected by the rule; someone able to resist can do so. Everyone has a way out, yet the rule still licenses overriding an able person who simply says no. Neither this experiment nor an assumption about unused defenses enters the five-duty proof.

### 6.6. Which step changes the verdict?

Return to Alice and Bob. In [the audit](checks/BookAudit.lean), `bike_rival` keeps the refused bicycle taking, the resource saving, the requirement that a positive command be feasible, and the rule’s equal treatment of like cases. Remove the restriction on the middle categories for this taking and the rule can call it neutral. Both taking and refraining are then permitted. Restore the restriction and the very same rule cannot supply a valid classification for the taking. Conversely, `no_positive_test` shows why the middle restriction alone would leave a mandatory imposition available.

`cost` checks the argument backwards. Fix a case that fails the positive test and counts as an imposition. On those facts, **having a classification that passes both tests is equivalent to a duty to refrain**. In reverse, a duty to refrain already fits the last category. This measures the strength of the combined requirements on those cases. It does not make the philosophical argument for the requirements circular.

Can the method cover all five descriptions? `five_by_elimination` does so with two explicit choices: test only the positive command for shared valid authorization, and count each targeted initiation as imposed. The [witness](checks/BookAudit.lean) uses lack of valid authorization for this broader reading of imposition. This covers incapacity even without a spoken refusal, a step not established by the lighter example. The same rule leaves both the agreed transfer and the defensive response optional. The proof does not classify real emergencies or establish title.

### 6.7. Does the permission itself pass UPB?

Molyneux expressly rejects the suggestion that personal preferences *may* be violently imposed, contrasting it with *must* in the first test, subsection 3.[1] In *Essential Philosophy*, his $10,000 example asks what happens if both people have the right to impose conflicting desires. In the theft discussion he also asks whether the owner can will the taking while it remains against the owner’s will.[5] These are reasons to test permission directly. We distinguish three readings; the formal tests are ours.

**First, justify the rule.** Fix what counts as a decisive reason for one plan over another. Call an answer supported if some rule passing Section 5’s test explicitly gives it. Every express permission of a passing rule is then supported: the rule itself is a witness. More importantly, two passing rules cannot disagree on a question that both answer. A permission supplies an accepted way to exercise it. A ban would reject that very plan and so require a first decisive improvement, contradicting the first rule’s acceptance of it. This is `consistent` in [Enforcement](slim/Enforcement.lean). It applies even to two incomplete rules.

That argument does not tell us which reasons count. With the resource-saving comparison, the bicycle permission has a passing rule behind it even though Bob refuses. With the consent comparison that same rule fails. `old_rival` checks both verdicts. In `will_gap` we separately fix opposition in the earlier psychological test: there is no possible shared willing of the opposed taking, though shared willing of abstention is possible. This test holds opposition fixed by design; it does not infer a psychological state from missing authorization.

**Second, test the exercise.** Require that each publicly supportable permission for an initiation admit joint authorization of that very act. This suffices for all five duties given a live standard whose report passes (`five_from_exercise`). But if that report is complete, its answers are exactly the supported answers. The proposed test is then equivalent to `Covers` and, in the original model, to requiring valid recipient consent for each permitted initiation (`exercise_cost`, `original_cost`). We have not obtained a weaker foundation by moving the word “permission” into a public rule.

### 6.8. What exactly may Alice enforce?

**Third, test the demand being enforced.** Molyneux distinguishes enforceable moral preferences from other preferences and argues that self-defense is valid but need not be exercised.[1] This suggests a different reconstruction from §6.4. Instead of asking whether Alice must act, ask what Bob must refrain from doing if Alice is entitled to stop him.

> Proposed condition (`Warrant`): if a rule permits an intervention as enforcement against particular conduct, a rule passing under the same reasons must prohibit that conduct.

Return to the bicycle. Grant Bob the liberty to keep withholding it. He need not resist. Suppose we count Alice’s attempt to take it over his refusal, and the completed taking, as enforcement against that continued withholding. Apply the condition to each. Permission would require a supported ban on Bob’s withholding, but the passing rule already permits that very choice. The contradiction excludes each grant. A complete rule must explicitly prohibit each act, and a live two-choice standard leaves refraining available (`no_override`). Silence would not by itself be an express prohibition (`silence`).

Now apply the condition in the other direction. If Bob blocks an attempted taking, the conduct he stops is the attempt, which the protective rule already prohibits. He may defend or decline. This shows compatibility, not that the condition alone guarantees defensive permission: the example supplies the permission. It also leaves an agreed transfer optional. Bob’s title is given throughout.

The [audit](checks/EnforcementAudit.lean) uses the original abstract rule test on a smaller set of questions, each with the alternatives act and refrain. It swaps the two names without changing the answers. These are conditional permissions, not a simulation of the struggle or a guarantee of success. Each rule has its **own** comparison, constructed to favor the plans it accepts. The exercise tests what the formal requirements allow, not whether those comparisons have independent moral authority.

- `reciprocal_case`: the owner may withhold or resist; the other person may attempt or complete the taking. Each may abstain. Falsely recording assent is prohibited. The rule passes the abstract test but fails the proposed condition for both taking and defense against a permitted attempt.
- `protected_case`: both enforcement checks pass. The defensive permission is a positive example where the condition actually has to supply a supported ban.
- `distinct`: prohibiting active resistance still leaves quiet withholding permitted. A ban on resistance cannot substitute for a ban on withholding.
- `without_liberty`: a rule forbidding the owner to withhold can satisfy both enforcement checks while permitting the taking. That is why the liberty to withhold is a separate input.

**What remains disputed?** A taker might say, “I’m not claiming you owe me the bicycle. I’m saying I may take it even though you may keep it.” Nothing in the abstract rule test classifies a physical override as enforcement of a binding demand. The selection of the conduct being stopped and the demand for a supported ban are substantive. `local_cost` checks the reverse direction: once the contrary conduct is permitted under a passing rule, the proposed condition for that particular link is equivalent to excluding that intervention’s permission. If the grant is absent, the conditional requirement is automatically satisfied. This is a local equivalence, not a claim that every general theory of enforcement is circular.

### 6.9. Can the duty stand without the permission?

Suppose Alice says, “I am entitled to enforce the demand that you stop withholding your bicycle.” What must she establish about **Bob’s** conduct? Compare that with “I may try to take it, but you owe me nothing.” The second speaker denies that she is collecting on an obligation. Whether she can coherently say this is the question, not something to decide by naming her act.

Molyneux writes that “morality is defined as an enforceable subset of UPB” and that “universally preferable” translates to “objectively required.” He also calls any theory justifying or denying the use of violence a moral theory.[1] Testing a theory that permits Alice to act and testing the demand that Bob stop withholding do different work. We reconstruct the stronger reading by applying the subset condition to **the precise demand imposed on Bob**. We do not infer a moral requirement from whatever might be necessary for Alice to achieve her private goal.

**Proof.** Fix a public standard and the alternatives open to Bob, without removing a choice merely because Alice could prevent it. Suppose the demand is justly enforceable. On this reading:

1. Bob has at least one morally permitted way to comply (`Admissible`).
2. Compliance cannot be merely optional: the standard cannot allow both compliance and noncompliance (`NotOptional`).

If Bob had a permitted way to keep withholding the bicycle, that way and the permitted way to comply would make compliance optional. This contradicts 2. So every permitted plan avoids withholding. That is a duty on Bob, not a duty on Alice to intervene. Conversely, if Bob may withhold, Alice cannot justly enforce that demand. Neither inference requires Bob to resist.

**What “independent” means here.** [Demand](slim/Demand.lean) proves that the rule reporting only the prohibition, with no entry granting anyone permission, passes the same public test (`independent`). There is also an exact check using just Bob’s alternatives: given a passing standard, a ban is supportable if and only if every plan exhibiting the conduct has a decisively better alternative (`criterion`). In one direction, take the first step in the correction of a rejected plan. In the other, such a step rules out acceptance. Even changing comparisons elsewhere cannot defeat this ban if the local improvements survive and some standard still passes (`invariant`). This is independence from the permission entry, **not** proof that the reasons themselves were chosen independently, that the duty predates all changes in circumstances, or that anyone has actually supplied those reasons for Bob.

**Application and limit.** `Scope` says that permission for the specified intervention would make the exact demand justly enforceable. With this link, `warrant` derives §6.8’s original `Enforcement.Warrant`. `Tests.bicycle` then rules out the attempt and the taking given Bob’s liberty, both links and a complete passing rule. `Tests.defense` checks the opposite direction: under the protective comparison there is a separate reason to reject the attempt, while Bob may defend or abstain. This does not make every duty enforceable or justify every means of enforcement.

The [reverse checks](checks/DemandAudit.lean) locate the cost. `price` in [Demand](slim/Demand.lean) shows that 1 and 2 together amount to support for a prohibition for each demand classified as enforceable. If we may freely select that class, finding one class satisfying both conditions and all the links is equivalent to the original warrants (`scope_price`). So the two conditions explain the demand reading rather than weaken it. `Tests.paired` shows why the distinction matters. The reciprocal rule can recognize an enforceable demand against falsifying assent, satisfy both conditions for its recognized demands and still allow both withholding and taking. It rejects the link from taking to the enforceability of surrender. The protective rule allows a real case of enforcement against an attempt. Each example uses its own fixed comparison. These are counterchecks on the reconstruction, not a refutation of every interpretation of UPB.

## 7. Conclusion

Alice can take the bicycle without Bob doing anything. The direct proof therefore tests what she may do to him, rather than what he owes her. Under the stated test, B fails even when Bob is asleep. The argument is complete for the opposed losses in §1. It does not cover every case of missing consent, and it does not establish title.

The open question is **why a rule permitting an initiated loss must answer to the affected party’s settled opposition**. Uniformity does not supply that principle, and ignoring the initiator’s private wish does not supply it either. The equivalence in §1.3 shows exactly where accepting the principle changes the result. Readers who accept it need no further argument about surrender. Readers seeking a deduction from impartiality alone have a checked counterexample to that inference.

## Reproduction

For §1 see [Imposition](slim/Imposition.lean), [the cases and counterexamples](checks/ImpositionAudit.lean) and [all 20 checks](checks/ImpositionChecks.lean). `from_consent` and `strictly_weaker` compare the two tests on original policies extended to records where settled opposition excludes assent. Those policies cannot read extra facts beyond their original scene. `limits` uses an event-sensitive rule instead.

For §6.9 see [Demand](slim/Demand.lean), [DemandAudit](checks/DemandAudit.lean) and [DemandChecks](checks/DemandChecks.lean). For §§6.7–6.8 see [Enforcement](slim/Enforcement.lean), [the four rules](checks/EnforcementAudit.lean) and [the checks](checks/EnforcementChecks.lean). For §§6.1–6.6 read [Book](slim/Book.lean), [BookAudit](checks/BookAudit.lean) and [BookChecks](checks/BookChecks.lean). Run `python3 verify.py --log replay.txt` from the project root. The `--core` shortcut checks only the earlier argument.

For the broader consent argument start with [the standalone proof](slim/Prohibitions.lean). `Slim.invalid` identifies the missing condition for valid authorization. `Slim.exclude` uses `Covers` to exclude permission. `Slim.prohibitions` adds `Live` to obtain the duty to refrain. The [replay](checks/Replay.lean) proves the original five-duty statement on its original domain and compares the two versions of `Covers` in both directions. The [reading guide](README.md) separates this proof from the ranking argument, the regression tests and the earlier paper. The [audit log](verification.txt) prints theorem types and logical axiom dependencies. A report of no axiom dependencies leaves the hypotheses in those statements in place.

## Sources

[1] https://freedomain.com/freedomain_books/universally-preferable-behaviour-a-rational-proof-of-secular-ethics/full-text — Stefan Molyneux. Universally Preferable Behaviour: A Rational Proof of Secular Ethics. See “UPB: Ethics or Aesthetics?”, the phrases “objectively required” and “enforceable subset of UPB”, “Premise 4: Correction Requires Universal Preferences,” the first test §3, the murder test, “Testing ‘Theft’,” and “Self-Defense.”
[2] https://raw.githubusercontent.com/morganthomas/upb-fixed/dcd00d649f7e7ddd7cd003bcc18d3f3f512758f6/Limitations.md — Morgan Thomas. Known Limitations of the Jurisdiction-Route Formalization. Revision dcd00d6.
[3] https://raw.githubusercontent.com/morganthomas/upb-fixed/dcd00d649f7e7ddd7cd003bcc18d3f3f512758f6/UPBJurisdiction.lean — Morgan Thomas. UPBJurisdiction.lean. Revision dcd00d6, especially JurisdictionUPB and no_take_from_owner.
[4] https://plato.stanford.edu/entries/rights — Leif Wenar and Rowan Cruft. “Rights.” Stanford Encyclopedia of Philosophy, 2025 revision. See the discussion of privileges and claims.

[5] https://freedomain.com/freedomain_books/essential-philosophy/full-text — Stefan Molyneux. Essential Philosophy. See “Theft and Universally Preferable Behaviour” and the $10,000 example in “Ethics Are Subjective.”
