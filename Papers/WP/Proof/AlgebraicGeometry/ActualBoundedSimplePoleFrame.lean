import Papers.WP.Proof.AlgebraicGeometry.ActualPencilExactFromRecurrence
import Papers.WP.Proof.AlgebraicGeometry.ActualSimplePoleRecurrence
import Papers.WP.Proof.AlgebraicGeometry.ActualSimplePoleSectionRank
import Papers.WP.Proof.AlgebraicGeometry.ActualSimplePoleAffinePencil
import Papers.WP.Proof.AlgebraicGeometry.ActualGeometricCoveringPencil

/-! A uniformly bounded homogeneous frame on the actual projected curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.BoundedPole

open PencilLift

namespace SimpleChart

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
    (C : SimpleChart q)

open PencilGrad

local notation "L" => actualZariskiLinePowerSections C.opens
local notation "D" => actualZariskiLinePowerSections_nonvanishing C.opens

set_option maxRecDepth 3800 in
set_option maxHeartbeats 1900000 in
-- Both degree-one sections and all recurrence equations use the same power transitions.
/-- The number of primitive generators of weight one is bounded using only
the pole order and the component count. -/
theorem bounded_frame [IsAlgClosed K] [IsReduced X] {genus : ℕ}
    (F : PrestableFieldFibre q genus) (d : ℕ) (hd : 2 * genus + 2 ≤ d) :
    let G := actualAffineSectionRing_grade q C.opens (C.transition d)
    let e := actualAffineSectionRing_gradeInclusion q C.opens (C.transition d) 1
    ∃ s t : L (C.transition d) 1,
      (∀ i, IsAffineOpen (C.opens i)) ∧
      IsAffineOpen (D (C.transition d) s) ∧ IsAffineOpen (D (C.transition d) t) ∧
      D (C.transition d) s ⊔ D (C.transition d) t = ⊤ ∧
      ∃ m r : ℕ, 2 + m ≤ 1 + d * Nat.card (IrreducibleComponent X) ∧
        Nonempty (Frame K G (e s) (e t) (weight m r) none) := by
  let : IsProper q := F.proper
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let : IsNoetherian X := ⟨⟩
  let : Finite (IrreducibleComponent X) :=
    (NoetherianSpace.finite_irreducibleComponents (α := ↥X)).to_subtype
  let : Module.Finite K (nativeStructureCohomology q 1) := F.finiteH1
  have hg : Module.finrank K (nativeStructureCohomology q 1) = genus := F.genus
  have hC : Function.Bijective (affineGroundConstantsTop q) := F.constants
  obtain ⟨b, f, hp, hV, hT, hcov⟩ := C.affine_pencil F d hd
  have h₁ : Matches C.t (d * 1) (C.t ^ d) (1 : Γ(X, C.V)) := by
    unfold Matches
    rw [mul_one, map_pow, map_one, mul_one]
  have h₂ : Matches C.t (d * 1) (1 + C.t * b) f := by rw [mul_one]; exact hp
  let s := C.sectionOf (C.t ^ d) 1 h₁
  let t := C.sectionOf (1 + C.t * b) f h₂
  have hs : D (C.transition d) s = C.V := by
    unfold s
    rw [basic_sectionOf, X.basicOpen_pow _ (show 0 < d by omega),
      C.basic, X.basicOpen_of_isUnit isUnit_one, sup_eq_right.mpr inf_le_right]
  have ht : D (C.transition d) t = X.basicOpen (1 + C.t * b) ⊔ X.basicOpen f :=
    C.basic_sectionOf _ _ h₂
  have hsA : IsAffineOpen (D (C.transition d) s) := hs.symm ▸ hV
  have htA : IsAffineOpen (D (C.transition d) t) := ht.symm ▸ hT
  have hst : D (C.transition d) s ⊔ D (C.transition d) t = ⊤ := by
    rw [hs, ht, sup_comm, sup_assoc, sup_eq_right.mpr (X.basicOpen_le f), hcov]
  refine ⟨s,t,?_,hsA,htA,hst,?_⟩
  · rintro (_ | _)
    · exact C.affine
    · exact hV
  have hR := C.rank_sections hC.2 d
  have hs' := C.read_sectionOf _ _ h₁
  have ht' : IsCoprime (C.t ^ d) (C.read t false) := by
    rw [show C.read t false = _ from (C.read_sectionOf _ _ h₂).1]
    exact IsCoprime.pow_left ⟨-b, 1, by ring⟩
  have hdif (k : ℕ) (hk : 0 < k) : Difference C.t C.V (d * k) :=
    difference_bound q C.affine C.cover _ C.basic _ (by
      rw [hg]
      exact (show 2 * genus + 1 ≤ d by omega).trans (Nat.le_mul_of_pos_right d hk))
  have hE := exact_of_recurrence q C.opens (C.transition d) C.opens_cover (C.units d) hC
    s t hst (affine_ne_top q F.dimension hsA) (affine_ne_top q F.dimension htA)
    (fun k => (hR k).1) (fun k hk => C.recurrence s t hs'.1 hs'.2 ht' (hdif k hk))
  obtain ⟨m,r,hm,-,hfr⟩ := hE.exists_frame
  have h := (hR 1).2
  rw [hm, mul_one] at h
  exact ⟨m,r,h,hfr⟩

end SimpleChart

end WP.AlgebraicGeometry.MarkedCurves.BoundedPole
