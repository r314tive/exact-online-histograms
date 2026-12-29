import CF6753.Minimax

/-!
Orbit reduction for suffix certificates. X records the true context used in
a proof of the occupancy equations. Only S is visible to the policy. Local
closure to a representative at each nonterminal extension, together with
transport of the *whole* transition system, suffices. Neither freeness nor
unique representatives nor a complete group multiplication table is needed.
-/
namespace CF6753.Orbit
open Finset

abbrev Raw (m K : ℕ) (S : Type) := S → Row (Fin m) (Box m K) S

structure Graph (m : ℕ) (S X : Type) where
  root : X
  next : X → Fin m → X
  mult : X → S → ℚ
  counts : X → Fin m → ℕ
  level : X → ℕ

structure Move (m : ℕ) (S X : Type) where
  letter : Equiv.Perm (Fin m)
  state : Equiv.Perm S
  node : Equiv.Perm X

variable {m K : ℕ} {S X : Type}

def Graph.cert (g : Graph m S X) (scale : S → ℚ) (raw : Raw m K S) :
    Certificate (Fin m) (Box m K) S where
  scale := scale
  raw := raw
  copies w := g.mult (w.foldl g.next g.root)

variable (g : Graph m S X) (scale : S → ℚ) (raw : Raw m K S)

def NodeSym (u : Move m S X) (x : X) : Prop :=
  g.level (u.node x) = g.level x ∧
  (∀ i, g.counts (u.node x) (u.letter i) = g.counts x i) ∧
  (∀ s, g.mult (u.node x) (u.state s) = g.mult x s) ∧
  ∀ a, u.node (g.next x a) = g.next (u.node x) (u.letter a)

def RowSym (u : Move m S X) (s : S) : Prop :=
  scale (u.state s) = scale s ∧
  (∀ y, (raw (u.state s)).stopSkip (relabelBox K u.letter y) = (raw s).stopSkip y) ∧
  (∀ a y, (raw (u.state s)).stopRead (u.letter a) (relabelBox K u.letter y) = (raw s).stopRead a y) ∧
  (∀ t, (raw (u.state s)).goSkip (u.state t) = (raw s).goSkip t) ∧
  ∀ a t, (raw (u.state s)).goRead (u.letter a) (u.state t) = (raw s).goRead a t

def Sym (u : Move m S X) : Prop :=
  (∀ x, NodeSym g u x) ∧ ∀ s, RowSym scale raw u s

variable [NeZero m] [Fintype S]

def RowOK (s : S) : Prop := 0 < scale s ∧ (raw s).balanced (scale s)

def skip (x : X) (y : Box m K) : ℚ := ∑ s, g.mult x s * (raw s).stopSkip y
def read (x : X) (a : Fin m) (y : Box m K) : ℚ := ∑ s, g.mult x s * (raw s).stopRead a y

def Answers (x : X) : Prop :=
  ∀ y, skip g raw x y = common (boxSuffixLaw m K (g.counts x)) [] y ∧
    ∀ a, skip g raw x y + read g raw x a y = boxSuffixLaw m K (g.counts x) [a] y

def Flows (x : X) : Prop :=
  ∀ a t, (∑ s, g.mult x s * ((raw s).goSkip t + (raw s).goRead a t)) =
      g.mult (g.next x a) t * scale t

def Counts (x : X) : Prop :=
  ∀ a i, g.counts (g.next x a) i = g.counts x i + if a = i then 1 else 0

def Local (x : X) (D : ℕ) : Prop :=
  Answers g raw x ∧ (g.level x + 1 < D → Flows g scale raw x ∧ Counts g x)

/-- Every nonterminal outgoing edge is checked, including all letters that
may coincide after quotienting. The permutation on each edge may differ. -/
def Reduced (z : Fin m → ℕ) (D : ℕ) (moves : List (Move m S X))
    (states : List S) (reps : List X) : Prop :=
  Dist (fun s => g.mult g.root s * scale s) ∧
  (∀ u ∈ moves, Sym g scale raw u) ∧
  (∀ s ∈ states, RowOK scale raw s) ∧
  (∀ s, ∃ u ∈ moves, u.state s ∈ states) ∧
  g.counts g.root = z ∧ g.level g.root = 0 ∧ g.root ∈ reps ∧
  ∀ x ∈ reps, Local g scale raw x D ∧ (g.level x + 1 < D →
    ∀ a, g.level (g.next x a) = g.level x + 1 ∧ ∃ u ∈ moves, u.node (g.next x a) ∈ reps)

section Law

omit [NeZero m] in
theorem suffix_congr {z : Fin m → ℕ} {v : List (Fin m)} {n : Fin m → ℕ}
    (hn : ∀ i, n i = z i + v.count i) (a : Fin m) (y : Box m K) :
    boxSuffixLaw m K z (v ++ [a]) y = boxSuffixLaw m K n [a] y := by
  have hs : ∑ i, n i = (∑ i, z i) + v.length := by
    simp only [hn, sum_add_distrib, sum_count]
  simp only [boxSuffixLaw, suffixLaw, List.length_append, List.count_append, hs,
    hn, sum_add_distrib, sum_count, ← Nat.add_assoc]

omit [NeZero m] in
theorem suffix_equiv {n b : Fin m → ℕ} (σ : Equiv.Perm (Fin m))
    (hn : ∀ i, b (σ i) = n i) (a : Fin m) (y : Box m K) :
    boxSuffixLaw m K b [σ a] (relabelBox K σ y) = boxSuffixLaw m K n [a] y := by
  have hs : (∑ i, b i) = ∑ i, n i := by
    rw [← Equiv.sum_comp σ b]
    simp only [hn]
  have hc : ∀ i, ([σ a] : List (Fin m)).count (σ i) = ([a] : List (Fin m)).count i := by
    intro i
    simp only [List.count_singleton, beq_iff_eq, EmbeddingLike.apply_eq_iff_eq]
  have ht : (∑ i, ((relabelBox K σ y) i).val) = ∑ i, (y i).val := by
    exact Equiv.sum_comp σ.symm (fun i => (y i).val)
  have he : (∏ i, (b i + ([σ a] : List (Fin m)).count i).choose ((relabelBox K σ y) i).val) =
      ∏ i, (n i + ([a] : List (Fin m)).count i).choose (y i).val := by
    rw [← Equiv.prod_comp σ]
    simp only [hn, hc, relabelBox, Equiv.coe_fn_mk, Function.comp_apply, Equiv.symm_apply_apply]
  simp only [boxSuffixLaw, suffixLaw, ht, he, hs, List.length_singleton]

theorem common_equivariant {n b : Fin m → ℕ} (σ : Equiv.Perm (Fin m))
    (hn : ∀ i, b (σ i) = n i) (y : Box m K) :
    common (boxSuffixLaw m K b) [] (relabelBox K σ y) =
      common (boxSuffixLaw m K n) [] y :=
  common_equiv σ (relabelBox K σ) (suffix_equiv σ hn) y

end Law

section Transport

variable {g scale raw} {u : Move m S X} (h : Sym g scale raw u)

include h

omit [NeZero m] in
theorem Sym.pull_row (s : S) (hs : RowOK scale raw (u.state s)) : RowOK scale raw s := by
  obtain ⟨hb,sk,rd,gs,gr⟩ := h.2 s
  obtain ⟨hpos,ns,nr,ng,nh,eqsk,eqrd,eqb⟩ := hs
  have stop : (∑ y, (raw (u.state s)).stopSkip y) = ∑ y, (raw s).stopSkip y := by
    rw [← Equiv.sum_comp (relabelBox K u.letter)]
    simp only [sk]
  have cont : (∑ t, (raw (u.state s)).goSkip t) = ∑ t, (raw s).goSkip t := by
    rw [← Equiv.sum_comp u.state]
    simp only [gs]
  have rstop (a : Fin m) : (∑ y, (raw (u.state s)).stopRead (u.letter a) y) =
      ∑ y, (raw s).stopRead a y := by
    rw [← Equiv.sum_comp (relabelBox K u.letter)]
    simp only [rd]
  have rcont (a : Fin m) : (∑ t, (raw (u.state s)).goRead (u.letter a) t) =
      ∑ t, (raw s).goRead a t := by
    rw [← Equiv.sum_comp u.state]
    simp only [gr]
  exact ⟨by rwa [← hb], fun y => by rw [← sk]; exact ns _,
    fun a y => by rw [← rd]; exact nr _ _, fun t => by rw [← gs]; exact ng _,
    fun a t => by rw [← gr]; exact nh _ _,
    by rw [← stop, ← cont, eqsk], fun a => by rw [← rstop, ← rcont, eqrd],
    fun a => by rw [← stop, ← rstop, ← hb, eqb]⟩

omit [NeZero m] in
theorem Sym.skip_eq (x : X) (y : Box m K) :
    skip g raw (u.node x) (relabelBox K u.letter y) = skip g raw x y := by
  unfold skip
  rw [← Equiv.sum_comp u.state]
  exact sum_congr rfl fun s _ => by rw [(h.1 x).2.2.1 s, (h.2 s).2.1 y]

omit [NeZero m] in
theorem Sym.read_eq (x : X) (a : Fin m) (y : Box m K) :
    read g raw (u.node x) (u.letter a) (relabelBox K u.letter y) = read g raw x a y := by
  unfold read
  rw [← Equiv.sum_comp u.state]
  exact sum_congr rfl fun s _ => by rw [(h.1 x).2.2.1 s, (h.2 s).2.2.1 a y]

theorem Sym.pull_answers (x : X) (ha : Answers g raw (u.node x)) : Answers g raw x := by
  intro y
  obtain ⟨hs,hr⟩ := ha (relabelBox K u.letter y)
  have hn := (h.1 x).2.1
  constructor
  · rw [← Sym.skip_eq h, hs, common_equivariant u.letter hn]
  · intro a
    rw [← Sym.skip_eq h, ← Sym.read_eq h, hr, suffix_equiv u.letter hn]

omit [NeZero m] in
theorem Sym.pull_flows (x : X) (hf : Flows g scale raw (u.node x)) : Flows g scale raw x := by
  intro a t
  have hi := hf (u.letter a) (u.state t)
  rw [← (h.1 x).2.2.2 a, (h.1 _).2.2.1 t, (h.2 t).1, ← Equiv.sum_comp u.state] at hi
  rw [← hi]
  exact sum_congr rfl fun s _ => by
    rw [(h.1 x).2.2.1 s, (h.2 s).2.2.2.1 t, (h.2 s).2.2.2.2 a t]

omit [NeZero m] [Fintype S] in
theorem Sym.pull_counts (x : X) (hc : Counts g (u.node x)) : Counts g x := by
  intro a i
  have hi := hc (u.letter a) (u.letter i)
  rw [← (h.1 x).2.2.2 a, (h.1 _).2.1 i, (h.1 x).2.1 i] at hi
  simpa only [EmbeddingLike.apply_eq_iff_eq] using hi

theorem Sym.pull_local (x : X) (D : ℕ) (hl : Local g scale raw (u.node x) D) :
    Local g scale raw x D := by
  refine ⟨Sym.pull_answers h x hl.1,fun hx => ?_⟩
  have := hl.2 ((h.1 x).1.symm ▸ hx)
  exact ⟨Sym.pull_flows h x this.1,Sym.pull_counts h x this.2⟩

end Transport

/-- Recursive semantic obligations on a factored true context. -/
def Covered (x : X) : ℕ → Prop
  | 0 => True
  | d+1 => Answers g raw x ∧ (d ≠ 0 → Counts g x ∧ Flows g scale raw x ∧
      ∀ a, Covered (g.next x a) d)

section Induction

variable {g scale raw} {u : Move m S X} {D : ℕ} {z : Fin m → ℕ}
    {moves : List (Move m S X)} {states : List S} {reps : List X}

/-- Transport a whole subtree. This allows different renamings on
successive edges without requiring the list to be closed under composition. -/
theorem Sym.pull_tree (h : Sym g scale raw u) (x : X) (d : ℕ)
    (ht : Covered g scale raw (u.node x) d) : Covered g scale raw x d := by
  induction d generalizing x with
  | zero => trivial
  | succ d ih =>
    rw [Covered] at ht ⊢
    refine ⟨Sym.pull_answers h x ht.1, fun hd => ?_⟩
    obtain ⟨hc,hf,hs⟩ := ht.2 hd
    refine ⟨Sym.pull_counts h x hc,Sym.pull_flows h x hf,fun a => ih (g.next x a) ?_⟩
    rw [(h.1 x).2.2.2 a]
    exact hs (u.letter a)

theorem Reduced.cover (h : Reduced g scale raw z D moves states reps) (x : X)
    (hx : x ∈ reps) (d : ℕ) (hd : g.level x + d = D) : Covered g scale raw x d := by
  obtain ⟨_,sym,_,_,_,_,_,localChecks⟩ := h
  induction d generalizing x with
  | zero => trivial
  | succ d ih =>
    obtain ⟨⟨ha,hf⟩,child⟩ := localChecks x hx
    rw [Covered]
    refine ⟨ha,fun hp => ?_⟩
    have hl : g.level x + 1 < D := by omega
    refine ⟨(hf hl).2, (hf hl).1,fun a => ?_⟩
    obtain ⟨hlv,v,hv,hy⟩ := child hl a
    have hs := sym v hv
    exact Sym.pull_tree hs _ _ (ih _ hy (by rw [(hs.1 _).1,hlv]; omega))

theorem Reduced.rows (h : Reduced g scale raw z D moves states reps) :
    (g.cert scale raw).rowsOK := by
  refine ⟨h.1,fun s => ?_⟩
  obtain ⟨v,hv,hs⟩ := h.2.2.2.1 s
  exact Sym.pull_row (h.2.1 v hv) s (h.2.2.1 _ hs)

theorem Covered.toTree {x : X} {d : ℕ}
    (ht : Covered g scale raw x d) (v : List (Fin m))
    (hw : v.foldl g.next g.root = x) (hn : ∀ i, g.counts x i = z i + v.count i) :
    (g.cert scale raw).tree (boxSuffixLaw m K z) v d = true := by
  induction d generalizing v x with
  | zero => rfl
  | succ d ih =>
    rw [Covered] at ht
    simp only [Certificate.tree,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq]
    constructor
    · intro y
      have hsk : (g.cert scale raw).outSkip v y = skip g raw x y := by
        simp only [Certificate.outSkip, Graph.cert, skip, hw]
      have hrd (a : Fin m) : (g.cert scale raw).outRead v a y = read g raw x a y := by
        simp only [Certificate.outRead, Graph.cert, read, hw]
      obtain ⟨hs,hr⟩ := ht.1 y
      constructor
      · rw [hsk,hs]
        symm
        exact common_equiv (Equiv.refl _) (Equiv.refl _) (suffix_congr hn) y
      · intro a
        rw [hsk,hrd,hr,suffix_congr hn]
    · by_cases hd : d = 0
      · exact Or.inl hd
      obtain ⟨hc,hf,hchild⟩ := ht.2 hd
      right
      constructor
      · intro a t
        simp only [Graph.cert,Certificate.mass,List.foldl_append,List.foldl_cons,List.foldl_nil,hw]
        exact hf a t
      · intro a
        refine ih (hchild a) (v ++ [a]) (by simp [List.foldl_append,hw]) ?_
        intro i
        simp only [hc a i, hn i, List.count_append, List.count_singleton, beq_iff_eq, add_assoc]

theorem Reduced.accept (h : Reduced g scale raw z D moves states reps) :
    (g.cert scale raw).check (boxSuffixLaw m K z) D = true := by
  rw [Certificate.check,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨h.rows,?_⟩
  have ht := h.cover g.root h.2.2.2.2.2.2.1 D (by rw [h.2.2.2.2.2.1, Nat.zero_add])
  exact ht.toTree [] rfl (fun i => by simp [h.2.2.2.2.1])

end Induction

section Execution

variable [Fintype X] [DecidableEq S] [DecidableEq X]

instance (u : Move m S X) : Decidable (Sym g scale raw u) := by
  unfold Sym NodeSym RowSym
  infer_instance

instance (s : S) : Decidable (RowOK scale raw s) := by
  unfold RowOK
  infer_instance

instance (x : X) (D : ℕ) : Decidable (Local g scale raw x D) := by
  unfold Local Answers Flows Counts
  infer_instance

instance (z : Fin m → ℕ) (D : ℕ) (moves : List (Move m S X)) (states : List S)
    (reps : List X) : Decidable (Reduced g scale raw z D moves states reps) := by
  unfold Reduced
  infer_instance

/-- Finite reference checker. A sparse implementation can instead prove
the individual conjuncts of Reduced and apply Reduced.accept directly. -/
def check (z : Fin m → ℕ) (D : ℕ) (moves : List (Move m S X)) (states : List S)
    (reps : List X) : Bool :=
  decide (Reduced g scale raw z D moves states reps)

theorem check_sound {z : Fin m → ℕ} {D : ℕ} {moves : List (Move m S X)}
    {states : List S} {reps : List X} (h : check g scale raw z D moves states reps = true) :
    (g.cert scale raw).check (boxSuffixLaw m K z) D = true :=
  (show Reduced g scale raw z D moves states reps from of_decide_eq_true h).accept

end Execution

section Seven

variable {T U : Start5 → Type} [∀ z, Fintype (T z)]
    (graphs : ∀ z, Graph 5 (T z) (U z))
    (scales : ∀ z, T z → ℚ) (rows : ∀ z, Raw 5 5 (T z))
    {actions : ∀ z, List (Move 5 (T z) (U z))}
    {privateReps : ∀ z, List (T z)} {trueReps : ∀ z, List (U z)}

theorem seven_accept (h : ∀ z ∈ sevenStarts,
    Reduced (graphs z) (scales z) (rows z) z 9 (actions z) (privateReps z) (trueReps z)) :
    sevenCheck (fun z => (graphs z).cert (scales z) (rows z)) = true :=
  List.all_eq_true.mpr (fun z hz => (h z hz).accept)

theorem zero14 [∀ z, DecidableEq (T z)] (h : ∀ z ∈ sevenStarts,
    Reduced (graphs z) (scales z) (rows z) z 9 (actions z) (privateReps z) (trueReps z)) :
    IsLeast (Minimax.achieved (boxLaw 5 5) 14) 0 :=
  Minimax.zero14 _ (seven_accept graphs scales rows h)

end Seven

end CF6753.Orbit
