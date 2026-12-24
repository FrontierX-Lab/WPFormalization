import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCyclicPeripheral
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRootRedArc

/-! Physical transport of the origin frontier at the next original folded leaf. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Brownian.BC.CyclicReroot

open Common WP.V5.Brownian.BC.Geometry OpeningHead
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Spectral.ConjugateExponentProof
open WP.Geometry.HyperbolicMargulis

private def originAtlasHeight (Γ : SurfaceGroup) (A : PSL2) (a : Deck Γ) (z : ℍ) : ℝ :=
  ((A⁻¹ * (a:PSL2)⁻¹) • z).im

private def originAtlasCell (Γ : SurfaceGroup) (A : PSL2) (a : Deck Γ) : Set ℍ :=
  {z | ∀ b : Deck Γ, originAtlasHeight Γ A b z ≤ originAtlasHeight Γ A a z}

private theorem originAtlasHeight_mul (Γ : SurfaceGroup) (A : PSL2)
    (a b : Deck Γ) (z : ℍ) :
    originAtlasHeight Γ A a ((b:PSL2) • z) = originAtlasHeight Γ A (b⁻¹*a) z := by
  simp [originAtlasHeight,Subgroup.coe_mul,mul_smul]

private theorem originAtlasCell_preimage (Γ : SurfaceGroup) (A : PSL2) (a b : Deck Γ) :
    (fun z : ℍ => (b:PSL2) • z) ⁻¹' originAtlasCell Γ A a =
      originAtlasCell Γ A (b⁻¹*a) := by
  ext z
  change (∀ d : Deck Γ, originAtlasHeight Γ A d ((b:PSL2) • z) ≤
      originAtlasHeight Γ A a ((b:PSL2) • z)) ↔ _
  simp only [originAtlasHeight_mul]
  constructor
  · intro h d
    simpa using h (b*d)
  · intro h d
    exact h (b⁻¹*d)

private theorem actual_origin_frontier_to_atlas_correspondence (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) :
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let P := finiteOriginUnitFrame t R
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let A : PSL2 := QuotientGroup.mk (R.cusps.atlas.scaling (R.cusps.labels i))
    ∃ e : Deck Γ ≃ Deck Γ, ∀ (b : Deck Γ) (z : ℍ),
      P⁻¹ • ((b:PSL2) • z) ∈ frontier (originHeightCell R.cusps.lift.group P) ↔
        z ∈ frontier (originAtlasCell Γ A (e b)) := by
  intro Γ P i A
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  let l := R.cusps.lift
  obtain ⟨a₀,hA⟩ := old_opening_left_origin_level_mem_deck_orbit t R
  have hHeight (u : ℍ) : (P⁻¹ • u).im = originAtlasHeight Γ A a₀ u := by
    have h : 1 / (P⁻¹ • u).im = 1 / (originAtlasHeight Γ A a₀ u) := by
      rw [(finiteOrigin_old_root_frame_coordinates t R u).2]
      rw [finiteOriginPeriod,inv_inv,div_div_eq_mul_div,one_mul]
      exact hA u
    have h₁ : (P⁻¹ • u).im ≠ 0 := (P⁻¹ • u).im_ne_zero
    have h₂ : originAtlasHeight Γ A a₀ u ≠ 0 := UpperHalfPlane.im_ne_zero _
    simpa only [one_mul] using ((div_eq_div_iff h₁ h₂).mp h).symm
  have hSite (u : ℍ) (b : l.group) :
      (inFrame P (b:SL(2,ℝ)) • (P⁻¹ • u)).im =
        originAtlasHeight Γ A ((l.equivalence b)⁻¹*a₀) u := by
    have hAct : inFrame P (b:SL(2,ℝ)) • (P⁻¹ • u) =
        P⁻¹ • ((l.equivalence b : PSL2) • u) := by
      unfold inFrame
      rw [mul_smul,mul_smul,smul_inv_smul]
      exact congrArg (fun v : ℍ => P⁻¹ • v) (CoherentLift.lift_action (Deck Γ) l b u).symm
    rw [hAct,hHeight,originAtlasHeight_mul]
  have hCell : (fun u : ℍ => P⁻¹ • u) ⁻¹' originHeightCell l.group P =
      originAtlasCell Γ A a₀ := by
    ext u
    change (∀ b : l.group, (inFrame P (b:SL(2,ℝ)) • (P⁻¹ • u)).im ≤ (P⁻¹ • u).im) ↔ _
    simp only [hSite,hHeight]
    constructor
    · intro h a
      let b := l.equivalence.symm (a₀*a⁻¹)
      have hb : (l.equivalence b)⁻¹*a₀ = a := by simp [b]
      simpa only [hb] using h b
    · intro h b
      exact h ((l.equivalence b)⁻¹*a₀)
  have hFront : (fun u : ℍ => P⁻¹ • u) ⁻¹' frontier (originHeightCell l.group P) =
      frontier (originAtlasCell Γ A a₀) := by
    rw [show (fun u : ℍ => P⁻¹ • u) = (Homeomorph.smul P⁻¹ : ℍ ≃ₜ ℍ) from rfl,
      Homeomorph.preimage_frontier]
    exact congrArg frontier hCell
  have hDeck (b : Deck Γ) (z : ℍ) :
      P⁻¹ • ((b:PSL2) • z) ∈ frontier (originHeightCell l.group P) ↔
        z ∈ frontier (originAtlasCell Γ A (b⁻¹*a₀)) := by
    change ((b:PSL2) • z) ∈ ((fun u : ℍ => P⁻¹ • u) ⁻¹' frontier (originHeightCell l.group P)) ↔ _
    rw [hFront]
    have he : (fun u : ℍ => (b:PSL2) • u) ⁻¹' frontier (originAtlasCell Γ A a₀) =
          frontier (originAtlasCell Γ A (b⁻¹*a₀)) := by
      rw [show (fun u : ℍ => (b:PSL2) • u) = (Homeomorph.smul (b:PSL2) : ℍ ≃ₜ ℍ) from rfl,
        Homeomorph.preimage_frontier]
      exact congrArg frontier (originAtlasCell_preimage Γ A a₀ b)
    exact Set.ext_iff.mp he z
  let e : Deck Γ ≃ Deck Γ := {
    toFun := fun b => b⁻¹*a₀
    invFun := fun a => a₀*a⁻¹
    left_inv := by intro b; simp
    right_inv := by intro a; simp }
  exact ⟨e,hDeck⟩

/-- The original physical spine, seen in the respective actual red
frontiers, is preserved by the same frame change as all of the folded
leaf charts. One fixed correspondence transports the genuine deck translates at every physical point. -/
theorem actual_successor_origin_frontier_correspondence (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) :
    let t' : StrictFiniteTree 0 := ⟨successorFiniteTree t.val,
      (successorCoordinates_free_iff t.val.1 t.val.2).mpr t.property⟩
    let E := successorGeometricVertexEquiv t.val
    let A := F.realize t
    let B := F.realize t'
    let Γ := actualGroup A.geometry.atlas A.geometry.holonomy
    let Δ := actualGroup B.geometry.atlas B.geometry.holonomy
    let P := finiteOriginUnitFrame t A
    let Q := finiteOriginUnitFrame t' B
    ∃ C : PSL2,
      (∀ v : Vertex (.inl t.val), IsLeaf (.inl t.val) v →
        C * A.geometry.atlas.chart v = B.geometry.atlas.chart (E v)) ∧
      ∃ Edeck : Deck Γ ≃ Deck Δ, ∀ (a : Deck Γ) (z : ℍ),
        P⁻¹ • ((a:PSL2) • z) ∈ frontier (originHeightCell A.cusps.lift.group P) ↔
          Q⁻¹ • (((Edeck a):PSL2) • (C • z)) ∈ frontier (originHeightCell B.cusps.lift.group Q) := by
  intro t' E A B Γ Δ P Q
  obtain ⟨C,hC,hChart,b,hH⟩ := actual_successor_origin_height_family F t
  let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let j : Fin (t'.val.1.numLeaves+2) := ⟨t'.val.1.numLeaves+1,by omega⟩
  let P₀ : PSL2 := QuotientGroup.mk (A.cusps.atlas.scaling (A.cusps.labels i))
  let Q₀ : PSL2 := QuotientGroup.mk (B.cusps.atlas.scaling (B.cusps.labels j))
  let e := conjugateDeckEquiv Γ Δ C hC
  let g : Deck Γ ≃ Deck Δ := e.toEquiv.trans (Equiv.mulRight b)
  have hHeight (a : Deck Γ) (z : ℍ) :
      originAtlasHeight Γ P₀ a z = originAtlasHeight Δ Q₀ (g a) (C • z) := hH a z
  have hCells (a : Deck Γ) :
      (fun z : ℍ => C • z) ⁻¹' originAtlasCell Δ Q₀ (g a) = originAtlasCell Γ P₀ a := by
    ext z
    change (∀ c : Deck Δ, originAtlasHeight Δ Q₀ c (C • z) ≤
      originAtlasHeight Δ Q₀ (g a) (C • z)) ↔
      ∀ d : Deck Γ, originAtlasHeight Γ P₀ d z ≤ originAtlasHeight Γ P₀ a z
    constructor
    · intro h c
      rw [hHeight,hHeight]
      exact h (g c)
    · intro h c
      obtain ⟨c,rfl⟩ := g.surjective c
      rw [←hHeight,←hHeight]
      exact h c
  have hFront (a : Deck Γ) :
      (fun z : ℍ => C • z) ⁻¹' frontier (originAtlasCell Δ Q₀ (g a)) =
        frontier (originAtlasCell Γ P₀ a) := by
    rw [show (fun z : ℍ => C • z) = (Homeomorph.smul C : ℍ ≃ₜ ℍ) from rfl,
      Homeomorph.preimage_frontier]
    exact congrArg frontier (hCells a)
  obtain ⟨f,hLeft⟩ := actual_origin_frontier_to_atlas_correspondence t A
  obtain ⟨k,hRight⟩ := actual_origin_frontier_to_atlas_correspondence t' B
  let Edeck := f.trans (g.trans k.symm)
  have hEq (a : Deck Γ) : k (Edeck a) = g (f a) := k.apply_symm_apply _
  refine ⟨C,hChart,Edeck,fun a z => ?_⟩
  rw [hLeft a z,hRight (Edeck a) (C • z),hEq a]
  exact (Set.ext_iff.mp (hFront (f a)) z).symm

/-- The original physical spine, seen in the respective actual red
frontiers, is preserved by the same frame change as all of the folded
leaf charts. The witnesses are actual deck translates of the point. -/
theorem actual_successor_origin_frontier_iff (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) :
    let t' : StrictFiniteTree 0 := ⟨successorFiniteTree t.val,
      (successorCoordinates_free_iff t.val.1 t.val.2).mpr t.property⟩
    let E := successorGeometricVertexEquiv t.val
    let A := F.realize t
    let B := F.realize t'
    let Γ := actualGroup A.geometry.atlas A.geometry.holonomy
    let Δ := actualGroup B.geometry.atlas B.geometry.holonomy
    let P := finiteOriginUnitFrame t A
    let Q := finiteOriginUnitFrame t' B
    ∃ C : PSL2,
      (∀ v : Vertex (.inl t.val), IsLeaf (.inl t.val) v →
        C * A.geometry.atlas.chart v = B.geometry.atlas.chart (E v)) ∧
      ∀ z : ℍ,
        (∃ a : Deck Γ, P⁻¹ • ((a:PSL2) • z) ∈ frontier (originHeightCell A.cusps.lift.group P)) ↔
          (∃ b : Deck Δ, Q⁻¹ • ((b:PSL2) • (C • z)) ∈ frontier (originHeightCell B.cusps.lift.group Q)) := by
  intro t' E A B Γ Δ P Q
  obtain ⟨C,hChart,e,he⟩ := actual_successor_origin_frontier_correspondence F t
  refine ⟨C,hChart,fun z => ?_⟩
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨e a,(he a z).mp ha⟩
  · rintro ⟨b,hb⟩
    obtain ⟨a,rfl⟩ := e.surjective b
    exact ⟨a,(he a z).mpr hb⟩

/-- At the actual leaf recoded as the next root, the old root stem in
its own folded chart projects to the true original red frontier. -/
theorem actual_successor_leaf_stem_on_origin_frontier (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) :
    let t' : StrictFiniteTree 0 := ⟨successorFiniteTree t.val,
      (successorCoordinates_free_iff t.val.1 t.val.2).mpr t.property⟩
    let E := successorGeometricVertexEquiv t.val
    let A := F.realize t
    let B := F.realize t'
    let Γ := actualGroup A.geometry.atlas A.geometry.holonomy
    let P := finiteOriginUnitFrame t A
    let v := E.symm (rootVertex (.inl t'.val))
    ∀ z ∈ oldOpeningRootVoronoiStem t' B,
      ∃ a : Deck Γ, P⁻¹ • ((a:PSL2) • (A.geometry.atlas.chart v • z)) ∈
        frontier (originHeightCell A.cusps.lift.group P) := by
  intro t' E A B Γ P v
  obtain ⟨C,hChart,hFront⟩ := actual_successor_origin_frontier_iff F t
  have hv : IsLeaf (.inl t.val) v := (WP.V5.CuspOpening.old_wp_cycle_isLeaf_iff t.val v).mp
    (by change IsLeaf (.inl t'.val) (E v); rw [show E v = rootVertex (.inl t'.val) from E.apply_symm_apply _]; rfl)
  have hChart' : C * A.geometry.atlas.chart v = 1 := by
    have he : C * A.geometry.atlas.chart v = B.geometry.atlas.chart (E v) := hChart v hv
    rw [show E v = rootVertex (.inl t'.val) from E.apply_symm_apply _,B.geometry.atlas.root_chart] at he
    exact he
  intro z hz
  apply (hFront (A.geometry.atlas.chart v • z)).mpr
  let Q := finiteOriginUnitFrame t' B
  have hq : Q⁻¹ • z ∈ frontier (originHeightCell B.cusps.lift.group Q) := by
    have hMem := mem_image_of_mem (fun u : ℍ => Q⁻¹ • u) hz
    rw [finiteOrigin_old_root_stem_eq_actual_red_arc t' B] at hMem
    exact hMem.1
  refine ⟨1,?_⟩
  change Q⁻¹ • ((1:PSL2) • (C • (A.geometry.atlas.chart v • z))) ∈ _
  simpa only [one_smul,←mul_smul,hChart'] using hq

end WP.V5.Brownian.BC.CyclicReroot
