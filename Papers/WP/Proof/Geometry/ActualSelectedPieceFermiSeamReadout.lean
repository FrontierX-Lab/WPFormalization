import Papers.WP.Proof.Geometry.ActualSelectedPieceContactSpine
import Papers.WP.Proof.Geometry.ActualContactFrontPhysicalPaths
import Papers.WP.Proof.Geometry.HyperbolicAxisUniqueness
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Periodic

/-! The original selected boundary period is also the exact physical
period and simple Fermi waist in the true doubled chamber. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial Axial.Classification Axial.CyclicCoordinates
open WP.V5.Stage1.CoreDoubleSeam WP.V5.Stage1.CompactCoreBoundary WP.V5.Stage1.PrimitiveTransport
open WP.V5.Stage1.FermiCollar
open WP.External.HyperbolicPacking

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] [DiscreteTopology Γ]
variable (F : Finset (Classes.Primitive Γ))
variable (hs : ∀ c ∈ F,
  InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
    (Ico 0 (Classes.length Γ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
variable (z : ℍ) (hz : z ∈ cutOpen Γ F)

local notation "Π" => pieceGroup Γ F z
local notation "C" => pieceDomain Γ F z
local notation "hI" => pieceDomain_invariant Γ F z
local notation "hC" => pieceDomain_closed Γ F z
local notation "hK" => pieceDomain_geodesicallyConvex Γ F z
local notation "hG" => pieceDomain_locallyGeodesicBoundary Γ F hs hd z hz
local notation "hZ" => component_subset_interior_domain Γ F z (mem_cutComponent Γ F z hz)
local notation "hB" => selected_piece_boundary_isCompact Γ F hs hd z hz
local notation "E" => wallEvenSL Π C z hZ
local notation "T" => seamClasses Π C hI hC hK hG z hZ hB

section

include hs hd hz

/-- One original actual boundary lift supplies a literal simple projected
Fermi waist in the double, with its unchanged original length and class. -/
theorem selected_piece_fermi_seam_readout
    (c : Classes.Primitive Γ) (hc : c ∈ F) (g : Γ)
    (hFront : axisLift Γ c g ⊆ frontier C) :
    letI : DiscreteTopology E := wallEvenSL_discrete Π C hI hC hK hG z hZ
    letI : IsCancelSMul E ℍ := wallEvenSL_free Π C hI hC hK hG z hZ
    let A : SL(2, ℝ) := cutLiftGenerator Γ c g
    ∃ (hA : 2 < |Matrix.trace A.val|) (d : Classes.Primitive E),
      d ∈ T ∧ A ∈ E ∧
      range (hyperbolicAxis A hA) = axisLift Γ c g ∧
      translationLength A = Classes.length Γ c ∧
      Classes.length E d = translationLength A ∧
      Classes.trace E d = OrbitSurface.projection E '' range (hyperbolicAxis A hA) ∧
      ∀ u : ℝ, InjOn (fun t : ℝ => OrbitSurface.projection E (hyperbolicAxis A hA (u+t)))
        (Ico 0 (translationLength A)) := by
  let : DiscreteTopology E := wallEvenSL_discrete Π C hI hC hK hG z hZ
  let : IsCancelSMul E ℍ := wallEvenSL_free Π C hI hC hK hG z hZ
  intro A
  let δ : Π := ⟨A,cutLiftGenerator_mem_pieceGroup Γ F hs hd z hz c hc g hFront⟩
  let u := cutLiftPrimitiveAxis Γ F hs hd z hz c hc g hFront
  have hDeck : u.deck = deckEquiv Π δ := rfl
  have hA := representedAxis_hyperbolic Π u δ hDeck
  have hPi : u.period = translationLength A := representedAxis_period_eq Π u δ hDeck
  have hRange : range u.axis = range (hyperbolicAxis A hA) :=
    representedAxis_range_eq Π u δ hA hDeck
  have hAxis : range (hyperbolicAxis A hA) = axisLift Γ c g :=
    hRange.symm.trans (cutLiftAxis_range Γ c g)
  let v := promoteClosedCutAxis Π C hI hC hK hG z hZ u
  let b := Classes.classOf Π u
  let d := Classes.classOf E v
  have hb : b ∈ boundaryClasses Π C hI hC hG hB := by
    apply (mem_boundaryClasses Π C hI hC hG hB b).mpr
    rw [show b = Classes.classOf Π u from rfl,Classes.trace_classOf,← projected_frontier_eq Π C hI]
    exact image_mono (hRange.trans hAxis ▸ hFront)
  have hd : d ∈ T := by
    have h := (mem_seamClasses Π C hI hC hK hG z hZ hB
      (promotePrimitiveClass Π C hI hC hK hG z hZ b)).mpr ⟨b,hb,rfl⟩
    rw [show b = Classes.classOf Π u from rfl,promotePrimitiveClass_classOf] at h
    exact h
  have hLen : Classes.length E d = translationLength A :=
    (Classes.length_classOf E v).trans hPi
  have hTrace : Classes.trace E d = OrbitSurface.projection E '' range (hyperbolicAxis A hA) := by
    rw [show d = Classes.classOf E v from rfl,Classes.trace_classOf]
    exact congrArg (fun s => OrbitSurface.projection E '' s) hRange
  refine ⟨hA,d,hd,wallEvenSL_contains Π C z hZ δ.property,hAxis,hPi.symm,hLen,hTrace,?_⟩
  have hStep (t : ℝ) : A • u.axis t = u.axis (t + u.period) := by
    have h := u.translates t
    rwa [hDeck,deckEquiv_apply] at h
  obtain ⟨s,hsAxis⟩ := Uniqueness.axis_eq_shift A hA u.axis u.isometry u.period u.period_pos hStep
  intro k
  apply FreeLoops.injOn_Ico_of_period_congruence _ (translationLength A)
    (translationLength_pos A hA)
  intro a b he
  have hEq : OrbitSurface.projection E (v.axis (k+a-s)) =
      OrbitSurface.projection E (v.axis (k+b-s)) := by
    change OrbitSurface.projection E (u.axis (k+a-s)) =
      OrbitSurface.projection E (u.axis (k+b-s))
    rw [hsAxis,hsAxis,sub_add_cancel,sub_add_cancel]
    exact he
  obtain ⟨j,hj⟩ := promoted_boundary_axis_congruence Π C hI hC hK hG z hZ u
    (hRange.trans hAxis ▸ hFront) (k+a-s) (k+b-s) hEq
  refine ⟨j,?_⟩
  change _ = _ + (j : ℝ) * u.period at hj
  rw [hPi] at hj
  linarith only [hj]

/-- Equal projected physical seams of two distinct boundary lifts in the
same chosen chamber come from one genuine intrinsic deck translate. -/
theorem selected_piece_same_double_seam_boundary_translate
    (A B' : Set ℍ) (hA : A ∈ pieceBoundaryLiftLines Γ F z)
    (hB' : B' ∈ pieceBoundaryLiftLines Γ F z) (ell : ℝ) (hEll : 0 < ell)
    (hMin : ∀ U ∈ pieceBoundaryLiftLines Γ F z, ∀ V ∈ pieceBoundaryLiftLines Γ F z,
      U ≠ V → ∀ x ∈ U, ∀ y ∈ V, ell ≤ dist x y)
    (hSame : OrbitSurface.projection E '' A = OrbitSurface.projection E '' B') :
    ∃ δ : Π, B' = (fun x : ℍ => δ • x) '' A := by
  let : DiscreteTopology E := wallEvenSL_discrete Π C hI hC hK hG z hZ
  let : IsCancelSMul E ℍ := wallEvenSL_free Π C hI hC hK hG z hZ
  obtain ⟨c,_,g,hAeq⟩ := hA.1
  have hNon : A.Nonempty := by
    rw [hAeq,axisLift_eq_normalized]
    exact range_nonempty _
  obtain ⟨x,hx⟩ := hNon
  have hp : OrbitSurface.projection E x ∈ OrbitSurface.projection E '' B' :=
    hSame ▸ mem_image_of_mem _ hx
  obtain ⟨y,hy,hxy⟩ := hp
  let x' : C := ⟨x,(hC).frontier_subset (hA.2 hx)⟩
  let y' : C := ⟨y,(hC).frontier_subset (hB'.2 hy)⟩
  have hLeft : Function.Injective (wallLeftMap Π C z hZ) :=
    (wallOrbitMap_isometry Π C z hZ hI hC hK hG 1
      (wallGeneratedGroup Π C z hZ).one_mem).injective
  have hP : restrictedProjection Π C x' = restrictedProjection Π C y' := by
    apply hLeft
    rw [wallLeftMap_restricted,wallLeftMap_restricted]
    exact hxy.symm
  have hPy : OrbitSurface.projection Π x = OrbitSurface.projection Π y :=
    congrArg Subtype.val hP
  obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Π _ _).mp hPy
  refine ⟨δ,?_⟩
  by_contra hn
  have hy' : y ∈ (fun u : ℍ => δ • u) '' A := ⟨x,hx,hδ⟩
  have h := hMin _ hB' _ (pieceBoundaryLiftLines_translate Γ F z δ hA) hn y hy y hy'
  rw [dist_self] at h
  exact hEll.not_ge h

end

end WP.Geometry.HyperbolicModel.FiniteCut
