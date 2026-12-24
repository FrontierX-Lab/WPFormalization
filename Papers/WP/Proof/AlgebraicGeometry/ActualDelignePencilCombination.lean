import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePencilFibre

/-! The moving section in the original section module, with exact
local representatives and chart domains. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type}
    (q : X ⟶ pt K) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

variable {e : ℕ} (s t : actualZariskiLinePowerSections O u e)
local notation "nv" => actualZariskiLinePowerSections_nonvanishing O u
local notation "ratio" => actualPositivePowerPencilCoordinate O u

private theorem res_scalar {V U : X.Opens} (h : V ≤ U) (a : K) :
    openCoefficientRestriction h (scalar q U a) = scalar q V a := by
  unfold scalar
  rw [← RingHom.comp_apply, ← openCoefficientRestriction_trans]

def pencil (a : K) : actualZariskiLinePowerSections O u e := by
  refine ⟨fun i => t.val i - scalar q (W O i) a * s.val i, ?_⟩
  intro i j
  let V := (⊤ : X.Opens) ⊓ (O i ⊓ O j)
  let l : V ≤ W O i := inf_le_inf_left _ inf_le_left
  let r : V ≤ W O j := inf_le_inf_left _ inf_le_right
  let B := openCoefficientRestriction (inf_le_right : V ≤ O i ⊓ O j)
  have hs : openCoefficientRestriction l (s.val i) =
      B (u i j ^ e) * openCoefficientRestriction r (s.val j) := s.property i j
  have ht : openCoefficientRestriction l (t.val i) =
      B (u i j ^ e) * openCoefficientRestriction r (t.val j) := t.property i j
  change openCoefficientRestriction l (_ - _ * _) =
    B (u i j ^ e) * openCoefficientRestriction r (_ - _ * _)
  rw [map_sub, map_sub, map_mul, map_mul, res_scalar, res_scalar, ht, hs, mul_sub]
  congr 1
  ac_rfl

local notation "D" => actualZariskiLinePowerSections_chartOpen O u

theorem chart_eq (hu : ∀ i j, IsUnit (u i j)) (i : ι) :
    X.basicOpen (s.val i) = nv s ⊓ O i := by
  apply le_antisymm
  · exact le_inf (le_iSup (D s) i) ((X.basicOpen_le (s.val i)).trans inf_le_right)
  intro x hx
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx.1
  have hj' := X.basicOpen_le (s.val j) hj
  have ht : x ∈ ((⊤ : X.Opens) ⊓ (O i ⊓ O j)) ⊓ D s j :=
    ⟨⟨trivial, hx.2, hj'.2⟩, hj⟩
  rw [← actualZariskiLinePowerSections_chartOpen_overlap O u s i j (hu i j)] at ht
  exact ht.2

variable (a : K)

theorem frame_cover (hu : ∀ i j, IsUnit (u i j)) (hc : nv s ⊔ nv t = ⊤) (i : ι) :
    W O i ≤ X.basicOpen (s.val i) ⊔ X.basicOpen ((pencil q O u s t a).val i) := by
  let z := (pencil q O u s t a).val i
  have ht : X.basicOpen (t.val i) ≤ X.basicOpen (s.val i) ⊔ X.basicOpen z := by
    have he : t.val i = z + scalar q (W O i) a * s.val i := (sub_add_cancel _ _).symm
    rw [he]
    apply (X.basicOpen_add_le _ _).trans
    rw [Scheme.basicOpen_mul]
    exact sup_le le_sup_right (inf_le_right.trans le_sup_left)
  intro x hx
  rcases (show x ∈ nv s ⊔ nv t from hc.symm ▸ hx.1) with hs | hv
  · exact Or.inl (by rw [chart_eq O u s hu i]; exact ⟨hs,hx.2⟩)
  · exact ht (by rw [chart_eq O u t hu i]; exact ⟨hv,hx.2⟩)

theorem frame_read (hu : ∀ i j, IsUnit (u i j)) (i : ι)
    (l : X.basicOpen (s.val i) ≤ nv s) :
    openCoefficientRestriction (X.basicOpen_le (s.val i)) ((pencil q O u s t a).val i) =
      openCoefficientRestriction (X.basicOpen_le (s.val i)) (s.val i) *
        openCoefficientRestriction l (ratio s t - scalar q (nv s) a) := by
  let h := X.basicOpen_le (s.val i)
  let m := le_inf l (h.trans inf_le_right)
  have ht : openCoefficientRestriction h (t.val i) =
      openCoefficientRestriction h (s.val i) * openCoefficientRestriction l (ratio s t) := by
    let k := inf_le_inf_right (O i) (le_top : nv s ≤ ⊤)
    have h' : openCoefficientRestriction k (t.val i) = openCoefficientRestriction k (s.val i) *
        openCoefficientRestriction inf_le_left (ratio s t) :=
      actualPositivePowerPencilCoordinate_on_window O u hu s t i
    have h'' := congrArg (openCoefficientRestriction m) h'
    rw [map_mul] at h''
    simp only [← RingHom.comp_apply, ← openCoefficientRestriction_trans] at h''
    exact h''
  change openCoefficientRestriction h (t.val i - scalar q (W O i) a * s.val i) = _
  rw [map_sub, map_mul, map_sub, mul_sub, res_scalar, res_scalar, ht, mul_comm (scalar q _ a)]

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
