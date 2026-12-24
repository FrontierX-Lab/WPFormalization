import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineOpenPowerMultiplication
import Papers.WP.Proof.AlgebraicGeometry.ActualPositivePowerPencilCoordinates

/-! Trivialization on the two nonvanishing opens by the original sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {X : Scheme.{0}} {ι : Type} (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

abbrev power (d : ℕ) := actualZariskiGluedLine O (fun i j => u i j ^ d)

private abbrev res {V W : X.Opens} (h : W ≤ V) := openCoefficientRestriction (X := X) h

private theorem windows (hO : iSup O = ⊤) (V : X.Opens) : V ≤ ⨆ i, V ⊓ O i := by
  rw [← inf_iSup_eq, hO, inf_top_eq]

private theorem coeff_eq (hO : iSup O = ⊤) {V : X.Opens} {a b : Γ(X, V)}
    (h : ∀ i, res (inf_le_left : V ⊓ O i ≤ V) a = res inf_le_left b) : a = b :=
  X.sheaf.eq_of_locally_eq' (fun i => V ⊓ O i) V
    (fun _ => homOfLE inf_le_left) (windows O hO V) a b h

/-- Scalar multiplication by a frame on the given open is a bijection. -/
theorem frame_bijective (hO : iSup O = ⊤) {V : X.Opens}
    (x : Γ(actualZariskiGluedLine O u, V)) (hx : ∀ i, IsUnit (x.val i)) :
    Function.Bijective (fun a : Γ(X, V) => a • x) := by
  let W : ι → X.Opens := fun i => V ⊓ O i
  have h (i : ι) : W i ≤ V := inf_le_left
  constructor
  · intro a b he
    apply coeff_eq O hO
    intro i
    exact (hx i).mul_right_cancel (congrArg
      (fun s : Γ(actualZariskiGluedLine O u, V) => s.val i) he)
  · intro z
    let v (i : ι) : Γ(X, W i) := z.val i * ↑((hx i).unit⁻¹)
    have hv (i : ι) : v i * x.val i = z.val i := by
      dsimp only [v]
      rw [mul_assoc, (hx i).val_inv_mul, mul_one]
    have compat : TopCat.Presheaf.IsCompatible X.presheaf W v := by
      intro i j
      let D := V ⊓ (O i ⊓ O j)
      let ri := res (inf_le_inf_left V (inf_le_left : O i ⊓ O j ≤ O i))
      let rj := res (inf_le_inf_left V (inf_le_right : O i ⊓ O j ≤ O j))
      let r := res (inf_le_right : D ≤ O i ⊓ O j)
      have hx' : ri (x.val i) = r (u i j) * rj (x.val j) := x.property i j
      have hz : ri (z.val i) = r (u i j) * rj (z.val j) := z.property i j
      have he : ri (v i) = rj (v j) := by
        apply ((hx i).map ri).mul_right_cancel
        rw [← map_mul, hv, hz, hx', ← hv j, map_mul]
        ac_rfl
      have hD : W i ⊓ W j ≤ D :=
        le_inf (inf_le_left.trans inf_le_left)
          (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
      have he' := congrArg (res hD) he
      dsimp only [ri, rj, res] at he'
      rw [← RingHom.comp_apply, ← RingHom.comp_apply, ← openCoefficientRestriction_trans,
        ← openCoefficientRestriction_trans] at he'
      exact he'
    obtain ⟨a, ha, _⟩ := X.sheaf.existsUnique_gluing' W V (fun i => homOfLE (h i))
      (windows O hO V) v compat
    refine ⟨a, Subtype.ext (funext ?_)⟩
    intro i
    change res (h i) a * x.val i = z.val i
    exact (congrArg (· * x.val i) (ha i)).trans (hv i)

abbrev onOpen {d : ℕ} (s : actualZariskiLinePowerSections O u d) (V : X.Opens) :=
  openModuleRestriction (power O u d) (le_top : V ≤ ⊤) s

theorem onOpen_restrict {d : ℕ} (s : actualZariskiLinePowerSections O u d)
    {V W : X.Opens} (h : W ≤ V) :
    openModuleRestriction (power O u d) h (onOpen O u s V) = onOpen O u s W :=
  (openModuleRestriction_trans _ (le_top : V ≤ ⊤) h s).symm

theorem ratio_eq (hu : ∀ i j, IsUnit (u i j)) {d : ℕ}
    (s t : actualZariskiLinePowerSections O u d) :
    let V := actualZariskiLinePowerSections_nonvanishing O u s
    onOpen O u t V = actualPositivePowerPencilCoordinate O u s t • onOpen O u s V := by
  intro V
  apply Subtype.ext
  funext i
  let k := inf_le_inf_right (O i) (le_top : V ≤ ⊤)
  change res k (t.val i) = res (inf_le_left : V ⊓ O i ≤ V)
    (actualPositivePowerPencilCoordinate O u s t) * res k (s.val i)
  rw [mul_comm]
  exact actualPositivePowerPencilCoordinate_on_window O u hu s t i

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
