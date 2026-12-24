import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalOrbitVolume
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalEdgeDestination

/-! A destination label for each actual exterior orbit, independent of boundary coincidences. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory


open Leading Leading.Fixed WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.Joint
open WP.Geometry.HyperbolicGaps.Normal
open scoped ENNReal UpperHalfPlane MatrixGroups
variable {S : Fixed}

open MulAction OrderTrace
variable (hS : ∀ j, 0 < S.L j) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps)


abbrev exitOrbits := physicalOrbits (trueExits hS hd i σ)

def targetLabel (v : exitOrbits hS hd i σ) : {j : Fin S.n // j ≠ i} :=
  let D := census hS hd i σ
  let e : D.Edge := (seedWord_mem v).choose
  ⟨D.destination e,D.other e⟩

theorem targetLabel_orbit (v : exitOrbits hS hd i σ) (e : (census hS hd i σ).Edge)
    (he : (census hS hd i σ).edgeCode e ∈ v.val) :
    (targetLabel hS hd i σ v).val = (census hS hd i σ).destination e := by
  rw [← seedWord_orbit v] at he
  obtain ⟨u,hu⟩ := he
  apply (census hS hd i σ).edge_destination_mark S.M _ e u
  rw [(seedWord_mem v).choose_spec]
  exact hu

theorem targetLabel_surjective : Function.Surjective (targetLabel hS hd i σ) := by
  intro j
  let D := census hS hd i σ
  obtain ⟨e,he⟩ := D.edge_exists j.val j.property
  let v : exitOrbits hS hd i σ :=
    ⟨orbit S.G (D.edgeCode e),D.edgeCode e,⟨e,rfl⟩,rfl⟩
  exact ⟨v,Subtype.ext ((targetLabel_orbit hS hd i σ v e (mem_orbit_self _)).trans he)⟩

theorem targetLabel_length (v : exitOrbits hS hd i σ) (x : S.X) :
    (readWords x (seedWord v)).1 = S.L (targetLabel hS hd i σ v).val := by
  obtain ⟨ρ,rfl⟩ := Quot.exists_rep x
  let D := census hS hd i σ
  let T := census hS hd i ρ
  let e : D.Edge := (seedWord_mem v).choose
  have he : D.edgeCode e = seedWord v := (seedWord_mem v).choose_spec
  have hm : seedWord v ∈ Set.range T.edgeCode := by
    rw [T.edge_stable D S.F]
    exact seedWord_mem v
  obtain ⟨f,hf⟩ := hm
  obtain ⟨a,b,h,hb⟩ := D.edge_destination e
  obtain ⟨c,d,k,hd⟩ := T.edge_destination f
  obtain ⟨u,_,hu⟩ := BasedPair.label_eq.mp ((h.trans he).trans (k.trans hf).symm)
  rw [hu] at hd
  have ht : D.destination e = T.destination f := returns_unique (returns_conj hb u) hd
  change (BasedPair.lengths ρ (seedWord v)).1 = S.L (D.destination e)
  rw [ht,← hf]
  exact congrArg Prod.fst (T.signed_edge f).choose_spec.2

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
