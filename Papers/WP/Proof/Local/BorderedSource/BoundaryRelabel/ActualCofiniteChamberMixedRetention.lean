import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalWallHomeomorphChambers
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.FiniteTypeCore
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeCofiniteMixedCutCore
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningFinitePeripheralSigns

/-! The actual marked retwist of a retained cofinite chamber keeps
the original mixed admissibility when its literal coarse ends match. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedSource WP.V5.Stage1.CoherentLift
open WP.V5.CuspOpening (opening_isotopy_trans)

variable {R Γ Λ : CofiniteSurfaceGroup} {n m : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (A : Fin m → PSLAxis Γ.val) (B : Fin m → PSLAxis Λ.val)
  (v : Vertex Γ.val A) (w : Vertex Λ.val B)
  (rho : BorderedWP.MarkedRepresentation P L)
  (hGroup : rho.val.hom.range = Deck (componentSurface Γ.val A v))
  (E : Deck Γ.val ≃* Deck Λ.val)

include hGroup in
/-- The actual mixed holonomy inside the original parent deck group. -/
def actualCoarseChamberDeckEmbedding : Deck R.val →* Deck Γ.val :=
  rho.val.hom.codRestrict (Deck Γ.val) (fun b => by
    have hb : rho.val.hom b ∈ Deck (componentSurface Γ.val A v) := by
      rw [←hGroup]
      exact ⟨b,rfl⟩
    exact subgroupPSL_le Γ.val (componentStabilizer Γ.val A v) hb)

/-- The same marked holonomy after transporting the actual parent group. -/
def transportedCoarseChamberRepresentation : Representation R :=
  ⟨(Deck Λ.val).subtype.comp
    (E.toMonoidHom.comp (actualCoarseChamberDeckEmbedding A v rho hGroup))⟩

local notation "emb" => actualCoarseChamberDeckEmbedding A v rho hGroup
local notation "sig" => transportedCoarseChamberRepresentation A v rho hGroup E

private theorem embedded_original_deck_range :
    (emb).range = componentStabilizer Γ.val A v := by
  ext d
  constructor
  · rintro ⟨b,rfl⟩
    have hd : (emb b : PSL2) ∈ Deck (componentSurface Γ.val A v) := hGroup ▸ ⟨b,rfl⟩
    obtain ⟨e,he,heq⟩ := Subgroup.mem_map.mp hd
    exact (Subtype.ext heq : e = emb b) ▸ he
  · intro hd
    have hP : (d : PSL2) ∈ Deck (componentSurface Γ.val A v) := Subgroup.mem_map.mpr ⟨d,hd,rfl⟩
    have hR : (d : PSL2) ∈ rho.val.hom.range := by rwa [hGroup]
    obtain ⟨b,hb⟩ := hR
    exact ⟨b,Subtype.ext hb⟩

private theorem transported_coarse_deck_range
    (hStab : (componentStabilizer Γ.val A v).map E.toMonoidHom = componentStabilizer Λ.val B w) :
    (sig).hom.range = Deck (componentSurface Λ.val B w) := by
  have h := congrArg (fun T : Subgroup (Deck Λ.val) => T.map (Deck Λ.val).subtype) hStab
  change (sig).hom.range = (componentStabilizer Λ.val B w).map (Deck Λ.val).subtype
  rw [←h,Subgroup.map_map,←embedded_original_deck_range A v rho hGroup]
  rw [MonoidHom.map_range]
  rfl

set_option maxHeartbeats 2100000 in
-- The pulled-back core and representation range are compared in dependent PSL subgroups.
/-- The actual retained chamber stays in the original mixed admissible
space as its positive lengths vary with a fixed set of cusp labels. -/
theorem original_moving_mixed_admissibility_under_cofinite_chamber_transport
    (L' : Fin n → ℝ) (hNonnegative : ∀ i, 0 ≤ L' i)
    (hZero : ∀ i, L' i = 0 ↔ L i = 0)
    (hA : IsSimpleCut Γ.val A) (hB : IsSimpleCut Λ.val B)
    (hStab : (componentStabilizer Γ.val A v).map E.toMonoidHom = componentStabilizer Λ.val B w)
    (H : ℍ ≃ₜ ℍ) (hH : IsotopicToIdentity H)
    (hAct : ∀ d : Deck Γ.val, ∀ z : ℍ, H ((d : PSL2) • z) = (E d : PSL2) • H z)
    (hC : H '' componentRegion Γ.val A v = componentRegion Λ.val B w)
    (hCusp : ∀ d : Deck Γ.val, IsParabolicPSL (d : PSL2) ↔ IsParabolicPSL (E d : PSL2))
    (hEnd : ∀ i : Fin n, 0 < L' i →
      IsAxial ((sig).hom (P.generator i)) ∧ physicalLength ((sig).hom (P.generator i)) = L' i ∧
      H '' axisSet (rho.val.hom (P.generator i)) = axisSet ((sig).hom (P.generator i))) :
    BorderedWP.MixedAdmissible P L' sig := by
  have hRange := transported_coarse_deck_range A B v w rho hGroup E hStab
  have hFaith : Injective (sig).hom := by
    intro d e h
    apply rho.property.faithful
    have hE : E (emb d) = E (emb e) := Subtype.ext h
    exact congrArg Subtype.val (E.injective hE)
  have hDiscrete : DiscreteTopology (sig).hom.range := by
    rw [hRange]
    exact (componentSurface Λ.val B w).property.1
  have hTF := faithful_representation_range_torsionFree sig hFaith
  obtain ⟨hI,hArea⟩ := faithful_discrete_representation_core sig hFaith hDiscrete
  obtain ⟨F,hF,hFAct⟩ := rho.property.marking
  have hM : HasGeometricMarking R sig := by
    refine ⟨F.trans H,opening_isotopy_trans hF hH,fun d z => ?_⟩
    change H (F ((d : PSL2) • z)) = (E (emb d) : PSL2) • H (F z)
    rw [hFAct]
    exact hAct (emb d) (F z)
  have hCore₀ :
      CoreCover.coreDomain rho.val.hom.range = closure (componentRegion Γ.val A v) := by
    rw [hGroup]
    exact (WP.V5.Local.CutNielsen.Classical.finite_area_cut_core Γ.val A hA v Γ.property
      (WP.V5.Stage1.NativeQuotient.quotientGeometrySpecification _)
      (WP.V5.Stage1.NativeQuotient.quotientGeometrySpecification _)).1
  have hCore₁ : CoreCover.coreDomain (sig).hom.range = closure (componentRegion Λ.val B w) := by
    rw [hRange]
    exact (WP.V5.Local.CutNielsen.Classical.finite_area_cut_core Λ.val B hB w Λ.property
      (WP.V5.Stage1.NativeQuotient.quotientGeometrySpecification _)
      (WP.V5.Stage1.NativeQuotient.quotientGeometrySpecification _)).1
  have hCore : H '' CoreCover.coreDomain rho.val.hom.range = CoreCover.coreDomain (sig).hom.range := by
    rw [hCore₀,hCore₁,H.image_closure,hC]
  have hCusp' (d : Deck R.val) : IsParabolicPSL ((sig).hom d) ↔
      ∃ (i : Fin n) (c : Deck R.val) (m : ℤ), L' i = 0 ∧ m ≠ 0 ∧
        d = c * (P.generator i)^m * c⁻¹ := by
    refine (hCusp (emb d)).symm.trans ((rho.property.cusps d).trans ⟨?_,?_⟩)
    · rintro ⟨i,c,m,hi,hm,he⟩
      exact ⟨i,c,m,(hZero i).mpr hi,hm,he⟩
    · rintro ⟨i,c,m,hi,hm,he⟩
      exact ⟨i,c,m,(hZero i).mp hi,hm,he⟩
  refine {
    nonnegative := hNonnegative
    faithful := hFaith
    discrete := hDiscrete
    torsionFree := hTF
    marking := hM
    cusps := hCusp'
    boundary_axial := fun j hj => (hEnd j hj).1
    boundary_length := fun j hj => (hEnd j hj).2.1
    boundary_frontier := ?_
    core_interior_nonempty := hI
    core_finite := hArea }
  intro j hj
  have hj₀ : 0 < L j := lt_of_le_of_ne (rho.property.nonnegative j) (fun he =>
    (ne_of_gt hj) ((hZero j).mpr he.symm))
  rw [←(hEnd j hj).2.2,←hCore,←H.image_frontier]
  exact image_mono (rho.property.boundary_frontier j hj₀)

/-- The genuine interior side topology supplies the correct frontier
for the same target group. The only end premises are its actual
parabolic classes and physical arclength identities on the old waists. -/
theorem original_mixed_retains_admissibility_under_cofinite_chamber_transport
    (hA : IsSimpleCut Γ.val A) (hB : IsSimpleCut Λ.val B)
    (hStab : (componentStabilizer Γ.val A v).map E.toMonoidHom = componentStabilizer Λ.val B w)
    (H : ℍ ≃ₜ ℍ) (hH : IsotopicToIdentity H)
    (hAct : ∀ d : Deck Γ.val, ∀ z : ℍ, H ((d : PSL2) • z) = (E d : PSL2) • H z)
    (hC : H '' componentRegion Γ.val A v = componentRegion Λ.val B w)
    (hCusp : ∀ d : Deck Γ.val, IsParabolicPSL (d : PSL2) ↔ IsParabolicPSL (E d : PSL2))
    (hEnd : ∀ i : Fin n, 0 < L i →
      IsAxial ((sig).hom (P.generator i)) ∧ physicalLength ((sig).hom (P.generator i)) = L i ∧
      H '' axisSet (rho.val.hom (P.generator i)) = axisSet ((sig).hom (P.generator i))) :
    BorderedWP.MixedAdmissible P L sig := by
  exact original_moving_mixed_admissibility_under_cofinite_chamber_transport A B v w rho hGroup E
    L rho.property.nonnegative (fun _ => Iff.rfl) hA hB hStab H hH hAct hC hCusp hEnd

#print axioms transported_coarse_deck_range
#print axioms original_mixed_retains_admissibility_under_cofinite_chamber_transport

end WP.V5.BoundaryRelabelProposal
