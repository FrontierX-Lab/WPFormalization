import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShellDecompose

/-! Exact conditional independence of the stopped subtree and the
list of ancestors with their side branches. -/

noncomputable section
set_option autoImplicit false
open Set

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

def mass (C : Frames → Prop) : ℝ := ∑' p : {p // C p}, weight p.val

def joined (C : Frames → Prop) (P : Forest → Prop) (u : Forest) : Prop :=
  ∃ p t, C p ∧ P t ∧ plug p t = u

def hit (y : ℤ) (t : Forest) : Prop := floorLabel t y ≤ 0

variable {x y : ℤ} {right : Bool}

theorem amount_hit_zero (x : ℤ) : amount (hit x) = hitMass x := by
  exact (amount_hit x 0).trans (congrArg hitMass (sub_zero _))

theorem mass_nonneg (C : Frames → Prop) : 0 ≤ mass C :=
  tsum_nonneg fun _ => weight_nonneg _

theorem amount_subtype (P : Forest → Prop) :
    amount P = ∑' t : {t // P t}, treeWeight t.val := by
  classical
  refine Eq.trans ?_ (tsum_subtype {t | P t} treeWeight).symm
  apply tsum_congr
  intro t
  simp only [markedMass, indicator, mem_ofPred_eq]

theorem amount_range {α : Type} (f : α → Forest) (hf : Function.Injective f) :
    amount (fun t => t ∈ range f) = ∑' a, treeWeight (f a) := by
  rw [amount_subtype]
  exact ((Equiv.ofInjective f hf).tsum_eq (fun t => treeWeight t.val)).symm

theorem joined_product {C : Frames → Prop} {P : Forest → Prop}
    (hc : ∀ p, C p → valid right y x p) (hp : ∀ t, P t → hit y t) :
    amount (joined C P) = mass C * amount P := by
  let A := {p // C p}
  let B := {t // P t}
  let f : A × B → Forest := fun a => plug a.1.val a.2.val
  have hf : Function.Injective f := by
    rintro ⟨⟨p, h₁⟩, ⟨t, ht⟩⟩ ⟨⟨q, h₂⟩, ⟨u, hu⟩⟩ he
    obtain ⟨rfl, rfl⟩ := (hc _ h₁).split (hc _ h₂) (hp _ ht) (hp _ hu) he
    rfl
  have he : joined C P = fun t => t ∈ range f := by
    ext t
    constructor
    · rintro ⟨p, u, h₁, h₂, rfl⟩
      exact ⟨(⟨p, h₁⟩, ⟨u, h₂⟩), rfl⟩
    · rintro ⟨⟨⟨p, h₁⟩, ⟨u, h₂⟩⟩, rfl⟩
      exact ⟨p, u, h₁, h₂, rfl⟩
  have hs : Summable (fun a => treeWeight (f a)) :=
    treeWeight_sum.summable.comp_injective hf
  rw [he, amount_range f hf, hs.tsum_prod, amount_subtype P, mass]
  simp only [f, plug_weight, tsum_mul_left, tsum_mul_right]
  rfl

theorem valid_mass (right : Bool) (hy : 0 ≤ y) (hx : y ≤ x) :
    mass (valid right y x) * hitMass y = hitMass x := by
  have he : joined (valid right y x) (hit y) = hit x := by
    ext t
    constructor
    · rintro ⟨p, u, hp, hu, rfl⟩
      exact hp.hit hu
    exact decompose right hy hx
  rw [← amount_hit_zero y, ← amount_hit_zero x, ← he]
  exact (joined_product (right := right) (y := y) (x := x)
    (fun _ h => h) (fun _ h => h)).symm

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
