import CF6753.Checker

/-! No loss from the full certificate normal form. Every finite rational
policy attaining the benchmark everywhere has a canonical certificate,
independently of any particular compression strategy. -/
namespace CF6753

variable {A Y S : Type} [Fintype A] [Nonempty A] [Fintype Y] [Fintype S]
variable (p : Policy A Y S) (law : List A → Y → ℚ)

def Policy.canonical : Certificate A Y S where
  scale _ := 1
  raw := p.step
  copies := p.reach

omit [Fintype A] [Nonempty A] [Fintype Y] in
theorem Policy.canonical_mass (w : List A) : p.canonical.mass w = p.reach w := by
  funext s
  simp [canonical, Certificate.mass]

omit [Fintype A] [Nonempty A] [Fintype Y] in
theorem Policy.canonical_machine : p.canonical.machine = p := by
  unfold Certificate.machine
  rw [canonical_mass, Policy.reach_nil]
  cases p
  simp [canonical, Row.normalize]

omit [Fintype A] [Nonempty A] [Fintype Y] in
theorem Policy.canonical_flows (w : List A) : p.canonical.flowsOK w := by
  intro a t
  rw [canonical_mass, Policy.reach_snoc]
  rfl

theorem Policy.complete {D : ℕ} (hl : p.legal) (he : p.exactThrough law D)
    (hc : ∀ w, w.length < D → p.cost w = benchmark law w) :
    p.canonical.check law D = true := by
  have aux (w : List A) (d : ℕ) (hw : w.length + d = D) :
      p.canonical.tree law w d = true := by
    induction d generalizing w with
    | zero => rfl
    | succ d ih =>
      have hd : w.length < D := by omega
      simp only [Certificate.tree, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
      refine ⟨fun y => ⟨(Policy.tight_iff hl (he w hd)).mp (hc w hd) y,
        fun a => he w hd a y⟩, Or.inr ⟨p.canonical_flows w,fun a => ih _ ?_⟩⟩
      rw [List.length_append, List.length_singleton]
      omega
  rw [Certificate.check,Bool.and_eq_true,decide_eq_true_eq, Certificate.rowsOK,canonical_mass]
  exact ⟨⟨hl.1,fun s => ⟨zero_lt_one,hl.2 s⟩⟩,aux [] D (Nat.zero_add _)⟩

theorem Policy.check_iff (D : ℕ) :
    p.canonical.check law D = true ↔ p.legal ∧ p.exactThrough law D ∧
      ∀ w, w.length < D → p.cost w = benchmark law w := by
  constructor
  · intro h
    have := p.canonical.sound law D h
    rw [canonical_machine] at this
    exact ⟨this.1,this.2.1,this.2.2.1⟩
  · rintro ⟨hl,he,hc⟩
    exact p.complete law hl he hc

end CF6753
