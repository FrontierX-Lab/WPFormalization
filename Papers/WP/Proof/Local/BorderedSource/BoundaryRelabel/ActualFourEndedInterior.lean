import Papers.WP.Proof.Geometry.ActualCorePI1.IntrinsicInterior
import Papers.WP.Proof.Geometry.ActualFiniteCutInteriorArea
import Papers.WP.Proof.Geometry.ActualOrderedCoarseGenus
import Papers.WP.Proof.Topology.Annulus.ClosedLoopClasses
import Papers.WP.Proof.Local.ConformalWitness.ModelDictionaryCandidate.PlanarCapping
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.SurfaceMarkedPointMotion
import Papers.WP.Proof.Local.ConformalWitness.ActualCrossing.CrossingTransport
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FourPuncturesDoubleCrossing
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! Capping the actual standard free circles identifies the interior of a
genus-zero cut component with a sphere minus its original end marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Function Set _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology
open LeanEval.Topology.ClassificationOfSurfaces

namespace WP.V5.BoundaryRelabelProposal

open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableBoundary

/-- The stock planar interior is the actual sphere with precisely the
original free-side labels deleted. -/
def stockPlanarInteriorSphere (b : ℕ) (hb : 0 < b) :
    ((freeSideSet 0 b)ᶜ : Set (Quot (OrientableRel 0 b))) ≃ₜ
      ((range (planarCapCenter b hb))ᶜ : Set SphereRepresentative) := by
  let F := fun z : ((freeSideSet 0 b)ᶜ : Set (Quot (OrientableRel 0 b))) =>
    planarCapping b hb z.val
  have hRange : range F = (range (planarCapCenter b hb))ᶜ := by
    ext p
    constructor
    · rintro ⟨x,rfl⟩ ⟨j,he⟩
      have hx := (planarCapping_eq_center_iff b hb j x.val).mp he.symm
      exact x.property (mem_iUnion.mpr ⟨j,hx⟩)
    · intro hp
      obtain ⟨x,rfl⟩ := surjective_planarCapping b hb p
      have hx : x ∉ freeSideSet 0 b := by
        intro hx
        obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        exact hp ⟨j,((planarCapping_eq_center_iff b hb j x).mpr hj).symm⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  exact (isOpenEmbedding_planarCapping b hb).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hRange)

/-- The sphere punctured at any specified point has its actual planar stereographic coordinates. -/
def sphereComplementPlane (p : SphereRepresentative) : ({p}ᶜ : Set SphereRepresentative) ≃ₜ ℂ := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) := ⟨by simp⟩
  let e := stereographic' 2 p
  let E : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  exact ((Homeomorph.setCongr (stereographic'_source p).symm).trans e.toHomeomorphSourceTarget).trans
    ((Homeomorph.setCongr (stereographic'_target p)).trans
      ((Homeomorph.Set.univ _).trans (E.toHomeomorph.trans Complex.equivRealProdCLM.symm.toHomeomorph)))

/-- The finite punctures in the normalized plane chart, ordered by their
original sphere labels preceding the distinguished last puncture. -/
def fourPunctureFiniteMark : Fin 3 → ℂ := ![(-1 : ℂ),0,1]

private theorem fourPunctureFiniteMark_injective : Injective fourPunctureFiniteMark := by
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals first | rfl | norm_num [fourPunctureFiniteMark] at h

private theorem fourPuncturePlane_eq_compl : fourPuncturePlane = (range fourPunctureFiniteMark)ᶜ := by
  ext z
  constructor
  · rintro ⟨h₀,h₁,h₂⟩ ⟨i,hi⟩
    fin_cases i
    · exact h₀ hi.symm
    · exact h₁ hi.symm
    · exact h₂ hi.symm
  · intro h
    exact ⟨fun hz => h ⟨0,hz.symm⟩,fun hz => h ⟨1,hz.symm⟩,fun hz => h ⟨2,hz.symm⟩⟩

private def sphereFiniteMark (a : Fin 4 → SphereRepresentative) (ha : Injective a) (j : Fin 3) :
    ({a (Fin.last 3)}ᶜ : Set SphereRepresentative) :=
  ⟨a j.castSucc,fun h => Fin.castSucc_ne_last j (ha h)⟩

/-- The chart with the last sphere label at infinity can prescribe every
remaining label while retaining its exact identification. -/
theorem sphere_four_marked_points_plane
    (a : Fin 4 → SphereRepresentative) (ha : Injective a) :
    ∃ E : ({a (Fin.last 3)}ᶜ : Set SphereRepresentative) ≃ₜ ℂ,
      ∀ j : Fin 3, E (sphereFiniteMark a ha j) = fourPunctureFiniteMark j := by
  let e := sphereComplementPlane (a (Fin.last 3))
  let p := fun j : Fin 3 => e (sphereFiniteMark a ha j)
  have hp : Injective p := fun i j he => Fin.castSucc_injective 3
    (ha (congrArg Subtype.val (e.injective he)))
  let : ChartedSpace ℂ ℂ := chartedSpaceSelf ℂ
  obtain ⟨G,_,_,_,_,hG⟩ := WP.Topology.SurfaceMarkedPointMotion.exists_homeomorph_matching_marks
    (univ : Set ℂ) isOpen_univ isPreconnected_univ ∅ finite_empty p fourPunctureFiniteMark
    hp fourPunctureFiniteMark_injective (fun _ => ⟨mem_univ _,notMem_empty _⟩)
    (fun _ => ⟨mem_univ _,notMem_empty _⟩)
  exact ⟨e.trans G,hG⟩

/-- Any sphere with four distinct labelled points removed has the
explicit punctured plane as its actual interior. -/
theorem sphere_four_punctures_plane (a : Fin 4 → SphereRepresentative) (ha : Injective a) :
    Nonempty (((range a)ᶜ : Set SphereRepresentative) ≃ₜ fourPuncturePlane) := by
  obtain ⟨E,hE⟩ := sphere_four_marked_points_plane a ha
  let T : Set SphereRepresentative := {a (Fin.last 3)}ᶜ
  let U : Set T := Subtype.val ⁻¹' (range a)ᶜ
  let J : U ≃ₜ ((range a)ᶜ : Set SphereRepresentative) :=
    { toFun := fun p => ⟨p.val.val,p.property⟩
      invFun := fun p => ⟨⟨p.val,fun h => p.property ⟨Fin.last 3,h.symm⟩⟩,p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hU (p : T) : p ∈ U ↔ E p ∈ fourPuncturePlane := by
    rw [fourPuncturePlane_eq_compl]
    change p.val ∉ range a ↔ E p ∉ range fourPunctureFiniteMark
    apply not_congr
    constructor
    · rintro ⟨j,hj⟩
      revert hj
      refine Fin.lastCases ?_ (fun i => ?_) j
      · intro hj
        exact False.elim (p.property hj.symm)
      · intro hi
        have he : sphereFiniteMark a ha i = p := Subtype.ext hi
        exact ⟨i,(hE i).symm.trans (congrArg E he)⟩
    · rintro ⟨i,hi⟩
      exact ⟨i.castSucc,congrArg Subtype.val (E.injective ((hE i).trans hi))⟩
  exact ⟨J.symm.trans (E.subtype hU)⟩

open WP.External.ShortFillingGeometry
open WP.V5.Stage1.CorePI1
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open FiniteCut.OriginalBD FiniteCut.PhysicalCuspLabels FiniteCut.CuspPush

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => borderedGeometry Δ F z hz hf hs hd
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz

private theorem actual_intrinsicInterior_iff_not_boundary (p : (Q).Point) :
    p ∈ intrinsicInterior B ↔ p ∉ ConvexDomain.boundary Γ C := by
  have hImage : OrbitSurface.projection Γ '' interior C = interior (imageDomain Γ C) := by
    rw [← preimage_interior Γ C (pieceDomain_invariant Δ F z),
      (OrbitSurface.projection_surjective Γ).image_preimage]
  rw [IntrinsicBoundary.mem_intrinsicInterior]
  change p.val ∈ OrbitSurface.projection Γ '' cutComponent Δ F z ↔ _
  rw [← pieceDomain_interior_eq_component Δ F z hz,hImage]
  change p.val ∈ interior (imageDomain Γ C) ↔
    p.val ∉ frontier (imageDomain Γ C)
  exact ⟨fun hp hF => hF.2 hp,fun hF => by
    by_contra hp
    exact hF ⟨subset_closure p.property,hp⟩⟩

/-- On the actual intrinsic interior, deleting the original physical
cuffs and the standard cusp circles leaves exactly the stock interior. -/
theorem actual_cut_genus_zero_interior {b : ℕ} (hb : 0 < b)
    (hG : (B).genus = 0) (hB : (B).cusps + (B).boundaries = b) :
    Nonempty (intrinsicInterior B ≃ₜ
      ((freeSideSet 0 b)ᶜ : Set (Quot (OrientableRel 0 b)))) := by
  obtain ⟨_,m,U,_,_,hm,_,_,_,_,SB,_,_,_,hZ,_,E,_,hBorder⟩ :=
    borderedGeometry_genus_semantics Δ F z hz hf hs hd
  have hM : m = b := by
    change Nat.card (WP.Geometry.HyperbolicCusps.ParabolicCuspClass Γ) +
      Nat.card (ConnectedComponents (ConvexDomain.boundary Γ C)) = b at hB
    exact hm.trans ((Nat.add_comm _ _).trans hB)
  let S := WP.Topology.StandardOrientable.boundary (B).genus m
  let A := U.homeomorph '' neckSet Δ F z hz hf hs hd
  have hA : A ⊆ S := by
    intro x hx
    change x ∈ U.homeomorph '' neckSet Δ F z hz hf hs hd at hx
    rw [hZ] at hx
    obtain ⟨c,u,rfl⟩ := mem_iUnion.mp hx
    exact (SB ⟨.inr c,u⟩).property
  let e : intrinsicInterior B ≃ₜ (Subtype.val ⁻¹' Sᶜ : Set (Aᶜ : Set
      (WP.Topology.StandardOrientable.model (B).genus m))) := E.subtype (fun p =>
    (actual_intrinsicInterior_iff_not_boundary Δ F z hz hf hs hd p).trans (not_congr (hBorder p)))
  let j : (Subtype.val ⁻¹' Sᶜ : Set (Aᶜ : Set (WP.Topology.StandardOrientable.model (B).genus m))) ≃ₜ ↥(Sᶜ) :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,fun hx => x.property (hA hx)⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hOld : Nonempty (intrinsicInterior B ≃ₜ ↥((WP.Topology.StandardOrientable.boundary (B).genus m)ᶜ)) :=
    ⟨e.trans j⟩
  rw [hG,hM] at hOld
  cases b with
  | zero => exact False.elim ((Nat.lt_irrefl 0) hb)
  | succ b => exact hOld

/-- A genuine genus-zero four-ended chamber in the ambient quotient is
the sphere with the four labels of its own compact core deleted. -/
theorem actual_four_ended_component_sphere
    (hG : (B).genus = 0) (hB : (B).cusps + (B).boundaries = 4) :
    Nonempty (ambientComponentImage Δ F z ≃ₜ
      ((range (planarCapCenter 4 (by decide)))ᶜ : Set SphereRepresentative)) := by
  obtain ⟨e⟩ := actual_cut_genus_zero_interior Δ F z hz hf hs hd (by decide) hG hB
  exact ⟨(finiteCutInteriorAmbientHomeomorph Δ hf F hs hd z hz).symm.trans
    (e.trans (stockPlanarInteriorSphere 4 (by decide)))⟩

/-- The literal ambient four-ended chamber has the normalized plane
with the three finite punctures and its end at infinity. -/
theorem actual_four_ended_component_plane
    (hG : (B).genus = 0) (hB : (B).cusps + (B).boundaries = 4) :
    Nonempty (ambientComponentImage Δ F z ≃ₜ fourPuncturePlane) := by
  obtain ⟨e⟩ := actual_four_ended_component_sphere Δ F z hz hf hs hd hG hB
  obtain ⟨G⟩ := sphere_four_punctures_plane _ (planarCapCenter_injective 4 (by decide))
  exact ⟨e.trans G⟩

open WP.External.ShortLoopStraighteningGeometry
open WP.Topology.SimpleLoopPrimitive (mapLoop)
open WP.V5.Local.ConformalWitness.IntersectionCandidate
open WP.V5.Local.ConformalWitness.ActualCrossing

/-- Both stock transversely crossing circles give actual simple loops on
this original chamber, with their two intersections unchanged after
embedding into the ambient quotient. -/
theorem actual_four_ended_component_two_crossing_loops
    (hG : (B).genus = 0) (hB : (B).cusps + (B).boundaries = 4) :
    ∃ f g : ClosedLoop (OrbitSurface Δ), f.Simple ∧ g.Simple ∧
      f.trace ⊆ ambientComponentImage Δ F z ∧ g.trace ⊆ ambientComponentImage Δ F z ∧
      ∃ p q, p ≠ q ∧ f.trace ∩ g.trace = {p,q} ∧
        CrossAt f.trace g.trace p ∧ CrossAt f.trace g.trace q := by
  obtain ⟨e⟩ := actual_four_ended_component_plane Δ F z hz hf hs hd hG hB
  obtain ⟨f,g,hf,hg,p,q,hneq,hMeet,hp,hq,_,_⟩ := four_puncture_simple_loops_two_crossings
  let H : fourPuncturePlane → OrbitSurface Δ := Subtype.val ∘ e.symm
  have hHO : IsOpenEmbedding H := (ambientComponentImage_open Δ F z).isOpenEmbedding_subtypeVal.comp
    e.symm.isOpenEmbedding
  let hH : C(fourPuncturePlane,OrbitSurface Δ) := ⟨H,hHO.continuous⟩
  have hSimple {f : ClosedLoop fourPuncturePlane} (hf : f.Simple) : (mapLoop hH f).Simple :=
    fun _ hs₀ _ hs₁ he => hf hs₀ hs₁ (hHO.injective he)
  have hTrace (f : ClosedLoop fourPuncturePlane) : (mapLoop hH f).trace = H '' f.trace := by
    simp only [ClosedLoop.trace,mapLoop,ContinuousMap.coe_comp,← range_comp]
    rfl
  have hIn {f : ClosedLoop fourPuncturePlane} : (mapLoop hH f).trace ⊆ ambientComponentImage Δ F z := by
    rw [hTrace]
    rintro _ ⟨x,_,rfl⟩
    exact (e.symm x).property
  refine ⟨mapLoop hH f,mapLoop hH g,hSimple hf,hSimple hg,hIn,hIn,
    H p,H q,hHO.injective.ne hneq,?_,?_,?_⟩ <;> rw [hTrace,hTrace]
  · rw [← image_inter hHO.injective,hMeet,image_pair]
  · exact crossAt_openEmbedding H hHO f.trace g.trace p hp
  · exact crossAt_openEmbedding H hHO f.trace g.trace q hq

section SingleCuff

open FiniteCut.MarkedCut FiniteCut.GlobalFactory WP.Geometry.HyperbolicCusps

variable {n r k : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
variable (hS : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
  (Ico 0 (Classes.length Δ (κ i))))
variable (hD : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (β : Fin n ≃ ParabolicCuspClass Δ) (ι : Fin k ↪ Fin r)

local notation "CD" => cutData Δ κ hi hS hD hf β
local notation "K" => orderedCut Δ (κ ∘ ι)
local notation "hiK" => hi.comp ι.injective
local notation "hsK" => fun i : Fin k => hS (ι i)
local notation "hdK" => fun (i j : Fin k) h => hD (ι i) (ι j) (ι.injective.ne h)
local notation "aK" => componentEquiv Δ (κ ∘ ι) hiK hsK hdK hf β

/-- The physical chamber obtained by dropping one original separating
pants cuff is a four-ended plane chart that contains the entire dropped
geodesic and avoids every retained cuff. -/
theorem actual_single_cuff_four_ended_plane
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (CD).edgeVertex (e,0) ≠ (CD).edgeVertex (e,1))
    (hPants : ∀ a : Fin (CD).components, (CD).genus a = 0 ∧ (CD).boundaryCount a = 3) :
    let w := nativeOrderedParentLabel Δ κ hi hS hD hf β ι ((CD).edgeVertex (e,0))
    let W := componentImage Δ K ((aK).symm w)
    Nonempty (W ≃ₜ fourPuncturePlane) ∧ Classes.trace Δ (κ e) ⊆ W := by
  let w := nativeOrderedParentLabel Δ κ hi hS hD hf β ι ((CD).edgeVertex (e,0))
  let zK := lift Δ K ((aK).symm w)
  let hzK := lift_mem Δ K ((aK).symm w)
  let Bₖ := borderedGeometry Δ K zK hzK hf (orderedCut_simple Δ (κ ∘ ι) hsK)
    (orderedCut_disjoint Δ (κ ∘ ι) hdK)
  have hType := native_ordered_single_cuff_four_ended_pants Δ κ hi hS hD hf β ι e hOmit hNe hPants
  have hG : Bₖ.genus = 0 := hType.1
  have hB : Bₖ.cusps + Bₖ.boundaries = 4 :=
    (boundaryCount_eq_model Δ (κ ∘ ι) hiK hsK hdK hf β w).symm.trans hType.2.1
  refine ⟨actual_four_ended_component_plane Δ K zK hzK hf
    (orderedCut_simple Δ (κ ∘ ι) hsK) (orderedCut_disjoint Δ (κ ∘ ι) hdK) hG hB,?_⟩
  have hWhole := native_ordered_single_cuff_chamber_decomposition Δ κ hi hS hD hf β ι e hOmit
  change Classes.trace Δ (κ e) ⊆ componentImage Δ K ((aK).symm w)
  rw [show componentImage Δ K ((aK).symm w) = _ from hWhole]
  exact subset_union_right

end SingleCuff

#print axioms stockPlanarInteriorSphere
#print axioms actual_cut_genus_zero_interior
#print axioms actual_four_ended_component_sphere
#print axioms sphere_four_marked_points_plane
#print axioms sphere_four_punctures_plane
#print axioms actual_four_ended_component_plane
#print axioms actual_four_ended_component_two_crossing_loops
#print axioms actual_single_cuff_four_ended_plane

end WP.V5.BoundaryRelabelProposal
