import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.CyclicFunnelArea
import Papers.WP.Proof.Geometry.HyperbolicCyclicQuotient
import Papers.WP.Proof.Topology.CuspHeightRayStrip

/-! Compress an actual signed half-funnel in its cyclic cover, preserving
the physical angular period and fixing the inward truncation circle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.V5.Stage1.CylinderCompact WP.V5.Stage1.CylinderCalibration
open WP.Geometry.HyperbolicCusps.PushIn

variable (Γ : Subgroup SL(2, ℝ)) (g : SL(2, ℝ)) (hg : 2 < |Matrix.trace g.val|)
  (hΓ : Γ = Subgroup.zpowers g) (sign : ℝ) (hs : sign ≠ 0)

local notation "P" => AddCircle (translationLength g)
local notation "r" => fun q => sign * actualCyclicRadius Γ g hg hΓ q

/-- The physical cyclic cover has the actual period and the signed
transverse coordinate of the funnel. -/
def actualFunnelCoordinates : OrbitSurface Γ ≃ₜ P × ℝ := by
  subst Γ
  exact (quotientHomeomorph g hg).trans ((Homeomorph.prodComm ℝ P).trans
    (Homeomorph.prodCongr (Homeomorph.refl P)
      (Real.sinhHomeomorph.symm.trans (Homeomorph.mulLeft₀ sign hs))))

@[simp]
theorem actualFunnelCoordinates_radius (q : OrbitSurface Γ) :
    (actualFunnelCoordinates Γ g hg hΓ sign hs q).2 = r q := by
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
  subst Γ
  rfl

/-- Closed actual tails keep their original half-line coordinate,
including the physical end circle at level a. -/
def actualFunnelTailHomeomorph (a : ℝ) :
    P × Ici a ≃ₜ {q : OrbitSurface Γ | a ≤ r q} := by
  let E := actualFunnelCoordinates Γ g hg hΓ sign hs
  exact ({
    toFun := fun p => ⟨(p.1,p.2.val),p.2.property⟩
    invFun := fun p => (p.val.1,⟨p.val.2,p.property⟩)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
    continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _) } :
    P × Ici a ≃ₜ {p : P × ℝ | a ≤ p.2}).trans
      (E.subtype (fun q => by simp only [mem_ofPred_eq, E, actualFunnelCoordinates_radius])).symm

/-- The original outward closed half-cylinder can be pushed entirely into
the inner strip a ≤ r < 0 by the exact half-line compression. -/
def actualFunnelTailPushIn (a : ℝ) (ha : a < 0) :
    {q : OrbitSurface Γ | a ≤ r q} ≃ₜ {q : OrbitSurface Γ | a ≤ r q ∧ r q < 0} := by
  let E := actualFunnelCoordinates Γ g hg hΓ sign hs
  let e : P × Ico a 0 ≃ₜ {p : P × ℝ | a ≤ p.2 ∧ p.2 < 0} := {
    toFun := fun p => ⟨(p.1,p.2.val),p.2.property⟩
    invFun := fun p => (p.val.1,⟨p.val.2,p.property⟩)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
    continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _) }
  exact (actualFunnelTailHomeomorph Γ g hg hΓ sign hs a).symm.trans
    ((Homeomorph.prodCongr (Homeomorph.refl P) (heightRayStripHomeomorph a 0 ha)).trans
      (e.trans (E.subtype (fun q => by simp only [mem_ofPred_eq, E, actualFunnelCoordinates_radius])).symm))


theorem actualFunnelTailHomeomorph_coordinates (a : ℝ) (p : P × Ici a) :
    actualFunnelCoordinates Γ g hg hΓ sign hs (actualFunnelTailHomeomorph Γ g hg hΓ sign hs a p).val =
      (p.1,p.2.val) := by
  change (actualFunnelCoordinates Γ g hg hΓ sign hs)
    ((actualFunnelCoordinates Γ g hg hΓ sign hs).symm (p.1,p.2.val)) = _
  exact Homeomorph.apply_symm_apply _ _

theorem actualFunnelTailPushIn_coordinates (a : ℝ) (ha : a < 0)
    (q : {q : OrbitSurface Γ | a ≤ r q}) :
    actualFunnelCoordinates Γ g hg hΓ sign hs
      (actualFunnelTailPushIn Γ g hg hΓ sign hs a ha q).val =
      ((actualFunnelCoordinates Γ g hg hΓ sign hs q.val).1, heightCompress a 0 (r q.val)) := by
  let e := actualFunnelTailHomeomorph Γ g hg hΓ sign hs a
  let p := e.symm q
  have hp := actualFunnelTailHomeomorph_coordinates Γ g hg hΓ sign hs a p
  change actualFunnelCoordinates Γ g hg hΓ sign hs (e p).val = _ at hp
  rw [e.apply_symm_apply q] at hp
  change actualFunnelCoordinates Γ g hg hΓ sign hs
    ((actualFunnelCoordinates Γ g hg hΓ sign hs).symm
      (p.1,heightCompress a 0 p.2.val)) = _
  rw [Homeomorph.apply_symm_apply, hp, actualFunnelCoordinates_radius Γ g hg hΓ sign hs q.val |>.symm, hp]

/-- The half-funnel push fixes the actual inward circle pointwise. -/
theorem actualFunnelTailPushIn_fixed (a : ℝ) (ha : a < 0)
    (q : {q : OrbitSurface Γ | a ≤ r q}) (hq : r q.val = a) :
    (actualFunnelTailPushIn Γ g hg hΓ sign hs a ha q).val = q.val := by
  apply (actualFunnelCoordinates Γ g hg hΓ sign hs).injective
  rw [actualFunnelTailPushIn_coordinates, hq, heightCompress_base]
  exact Prod.ext rfl (hq.symm.trans (actualFunnelCoordinates_radius Γ g hg hΓ sign hs q.val).symm)


/-- The original homotopy moves every point on the inward side of the
physical wall within that same closed side. -/
theorem actual_funnel_tail_push_homotopy_preserving_core (a : ℝ) (ha : a < 0) :
    let T := {q : OrbitSurface Γ | a ≤ r q}
    let e := actualFunnelTailPushIn Γ g hg hΓ sign hs a ha
    let f : C(T,T) :=
      ⟨fun q => ⟨(e q).val,(e q).property.1⟩,
        (continuous_subtype_val.comp e.continuous).subtype_mk _⟩
    ∃ h : ContinuousMap.Homotopy (ContinuousMap.id T) f,
      (∀ t q, r q.val = a → h (t,q) = q) ∧
      ∀ t q, r q.val ≤ 0 → r (h (t,q)).val ≤ 0 := by
  let T := {q : OrbitSurface Γ | a ≤ r q}
  let E := actualFunnelCoordinates Γ g hg hΓ sign hs
  let e := actualFunnelTailPushIn Γ g hg hΓ sign hs a ha
  let S := actualFunnelTailHomeomorph Γ g hg hΓ sign hs a
  let f : C(T,T) :=
    ⟨fun q => ⟨(e q).val,(e q).property.1⟩,
      (continuous_subtype_val.comp e.continuous).subtype_mk _⟩
  let z (p : unitInterval × T) : ℝ := (S.symm p.2).2.val
  let w (p : unitInterval × T) : ℝ := heightCompress a 0 (z p)
  let k (p : unitInterval × T) : ℝ := (1-p.1.val)*z p + p.1.val*w p
  have hZ (p : unitInterval × T) : a ≤ z p := (S.symm p.2).2.property
  have hW (p : unitInterval × T) : a ≤ w p := (heightCompress_mem ha (hZ p)).1
  have hK (p : unitInterval × T) : a ≤ k p := by
    dsimp only [k]
    have h₁ := mul_le_mul_of_nonneg_left (hZ p) (sub_nonneg.mpr p.1.property.2)
    have h₂ := mul_le_mul_of_nonneg_left (hW p) p.1.property.1
    linarith
  have hZc : Continuous z :=
    continuous_subtype_val.comp (S.symm.continuous.comp continuous_snd).snd
  have hWc : Continuous w :=
    continuous_subtype_val.comp ((heightRayStripHomeomorph a 0 ha).continuous.comp
      (S.symm.continuous.comp continuous_snd).snd)
  have htc : Continuous (fun p : unitInterval × T => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hkc : Continuous k := ((continuous_const.sub htc).mul hZc).add (htc.mul hWc)
  let F : C(unitInterval × T,T) :=
    ⟨fun p => S ((S.symm p.2).1,⟨k p,hK p⟩),
      S.continuous.comp ((S.symm.continuous.comp continuous_snd).fst.prodMk (hkc.subtype_mk _))⟩
  have hc (q : T) : E q.val = ((S.symm q).1,(S.symm q).2.val) := by
    have h := actualFunnelTailHomeomorph_coordinates Γ g hg hΓ sign hs a (S.symm q)
    change E (S (S.symm q)).val = _ at h
    rwa [S.apply_symm_apply] at h
  have hZero (q : T) : F (0,q) = q := by
    change S ((S.symm q).1,⟨k (0,q),_⟩) = q
    have hk : k (0,q) = (S.symm q).2.val := by simp [k,z]
    have hp : ((S.symm q).1,⟨k (0,q),hK (0,q)⟩) = S.symm q :=
      Prod.ext rfl (Subtype.ext hk)
    rw [hp,S.apply_symm_apply]
  have hOne (q : T) : F (1,q) = f q := by
    apply Subtype.ext
    apply E.injective
    change E (S ((S.symm q).1,⟨k (1,q),hK (1,q)⟩)).val = E (e q).val
    rw [actualFunnelTailHomeomorph_coordinates, actualFunnelTailPushIn_coordinates, hc q]
    have heq : (S.symm q).2.val = r q.val :=
      (congrArg Prod.snd (hc q)).symm.trans
        (actualFunnelCoordinates_radius Γ g hg hΓ sign hs q.val)
    simp [k,w,z,heq]
  refine ⟨⟨F,hZero,hOne⟩, ?_, ?_⟩
  · intro t q hq
    change S ((S.symm q).1,⟨k (t,q),_⟩) = q
    have hz : (S.symm q).2.val = a :=
      ((congrArg Prod.snd (hc q)).symm.trans
         (actualFunnelCoordinates_radius Γ g hg hΓ sign hs q.val)).trans hq
    have hk : k (t,q) = (S.symm q).2.val := by
      simp only [k,w,z,hz,heightCompress_base]
      ring
    have hp : ((S.symm q).1,⟨k (t,q),hK (t,q)⟩) = S.symm q :=
      Prod.ext rfl (Subtype.ext hk)
    rw [hp,S.apply_symm_apply]
  · intro t q hq
    change r (S ((S.symm q).1, ⟨k (t,q), hK (t,q)⟩)).val ≤ 0
    have hEq := actualFunnelTailHomeomorph_coordinates Γ g hg hΓ sign hs a
      ((S.symm q).1, ⟨k (t,q), hK (t,q)⟩)
    have hCoord := (actualFunnelCoordinates_radius Γ g hg hΓ sign hs
      (S ((S.symm q).1, ⟨k (t,q), hK (t,q)⟩)).val).symm
    change r (S ((S.symm q).1, ⟨k (t,q), hK (t,q)⟩)).val =
      (E (S ((S.symm q).1, ⟨k (t,q), hK (t,q)⟩)).val).2 at hCoord
    rw [hCoord, hEq]
    have hz : z (t,q) ≤ 0 :=
      (((congrArg Prod.snd (hc q)).symm.trans
       (actualFunnelCoordinates_radius Γ g hg hΓ sign hs q.val))).le.trans hq
    exact add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.property.2) hz)
      (mul_nonpos_of_nonneg_of_nonpos t.property.1 (heightCompress_mem ha (hZ (t,q))).2.le)

/-- As a map into the original closed tail, the push has an actual
homotopy to the identity preserving every point of its inward circle. -/
theorem actual_funnel_tail_push_homotopy (a : ℝ) (ha : a < 0) :
    let T := {q : OrbitSurface Γ | a ≤ r q}
    let e := actualFunnelTailPushIn Γ g hg hΓ sign hs a ha
    let f : C(T,T) :=
      ⟨fun q => ⟨(e q).val,(e q).property.1⟩,
        (continuous_subtype_val.comp e.continuous).subtype_mk _⟩
    ∃ h : ContinuousMap.Homotopy (ContinuousMap.id T) f,
      ∀ t q, r q.val = a → h (t,q) = q := by
  obtain ⟨h,hFixed,_⟩ := actual_funnel_tail_push_homotopy_preserving_core Γ g hg hΓ sign hs a ha
  exact ⟨h,hFixed⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
