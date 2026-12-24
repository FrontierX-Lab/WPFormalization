import Papers.WP.Proof.Geometry.ActualSelectedPieceContactMotion
import Papers.WP.Proof.Geometry.ActualSelectedPieceOriginalCuff
import Papers.WP.Proof.Geometry.ActualSelectedPieceTorusEssential

/-! A finite-area actual cut component above pants area admits a new
original simple cuff with a bound from its actual area and the old cuff
length bound. This uses the very same physical contact frontier. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain CompleteFiniteType Axial
open WP.V5.Stage1.CoreDoubleSeam WP.V5.Stage1.CompactCoreBoundary
open WP.External.HyperbolicPacking WP.Critical.ShortConfiguration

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
local notation "μ" => OrbitSurface.area Π (imageDomain Π C)

section

include hs hd hz

/-- The original selected component's next genuinely new simple cuff
obeys a uniform additive budget from actual area and the old cut. -/
theorem exists_actual_selected_piece_new_simple_cuff_le_area_and_old_bound
    (hFinite : OrbitSurface.area Γ univ ≠ ⊤) (hF : F.Nonempty)
    (hArea : 2 * Real.pi < (μ).toReal) (bound : ℝ)
    (hOld : ∀ c ∈ F, Classes.length Γ c ≤ bound) :
    ∃ b : Classes.Primitive Γ, b ∉ F ∧ Classes.length Γ b ≤ 4*((μ).toReal + bound) ∧
      InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ b).axis)
        (Ico 0 (Classes.length Γ b)) ∧
      Classes.trace Γ b ⊆ ambientComponentImage Γ F z ∧
      ∀ c ∈ F, Disjoint (Classes.trace Γ b) (Classes.trace Γ c) := by
  let : DiscreteTopology E := wallEvenSL_discrete Π C hI hC hK hG z hZ
  let : IsCancelSMul E ℍ := wallEvenSL_free Π C hI hC hK hG z hZ
  let hED := WP.V5.Stage1.CoreCatalogue.even_finite_area Π C hI hC hK hG z hZ
    (pieceDomain_finite_area Γ hFinite F z hz)
  let B := completeBorderedGeometry E hED
  have hFront := selected_piece_frontier_nonempty Γ F z hz hF
  have hNC := selected_piece_not_isCyclic_of_finite_area_boundary Γ F hs hd z hz hFinite hFront
  obtain ⟨A,hA,A',hA',hAA',a,ell,hEll,ha,h₀,h₁,hMin,_,_⟩ :=
    exists_selected_piece_contact_arc Γ F hs hd z hz hNC hFront
  obtain ⟨d,hdF,p,hJ⟩ := hA.1
  obtain ⟨e,heF,q,hK'⟩ := hA'.1
  subst A
  subst A'
  obtain ⟨c,hc,b,hb,j,k,hj,hk,N,D,hN,hColl,hV,hE,hBudget⟩ :=
    selected_piece_contact_spine_advanced_frontier_length Γ F hs hd z hz hFinite
      d e hdF heF p q hA.2 hA'.2 hAA' a ha ell hEll h₀ h₁ hMin
  obtain ⟨x,hx,β,hPath,hLocal,hSub,hβ,hNot,hSimple⟩ :=
    actual_selected_piece_new_essential_frontier_from_contact_spine Γ F hs hd z hz hFinite hArea
      _ _ hA hA' hAA' a ha ell hEll h₀ h₁ hMin c b hc hb j k hj hk N D hN hColl hV hE
  obtain ⟨v,hv,hLen,hSimple',hTrace,hAway⟩ :=
    original_simple_cuff_length_of_doubled_essential_frontier Γ F hs hd z hz hFinite
      N D x hx β hPath hLocal hSub hβ hNot hSimple
  refine ⟨v,hv,?_,hSimple',hTrace,hAway⟩
  have hOne := Finset.single_le_sum
    (fun t _ => ((B).curves.representative t).period_pos.le) hβ
  rw [hLen]
  exact (hOne.trans hBudget).trans (by linarith only [hOld d hdF,hOld e heF])


/-- The same physical contact budget gives a new simple original cuff
in the selected one-holed torus, even at equality in the pants area. -/
theorem exists_actual_selected_torus_new_simple_cuff_le_area_and_old_bound
    (hFinite : OrbitSurface.area Γ univ ≠ ⊤) (hF : F.Nonempty)
    (hArea : (μ).toReal = 2 * Real.pi)
    (hGenus : (OriginalBD.borderedGeometry Γ F z hz hFinite hs hd).genus = 1) (bound : ℝ)
    (hOld : ∀ c ∈ F, Classes.length Γ c ≤ bound) :
    ∃ b : Classes.Primitive Γ, b ∉ F ∧ Classes.length Γ b ≤ 4*((μ).toReal + bound) ∧
      InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ b).axis)
        (Ico 0 (Classes.length Γ b)) ∧
      Classes.trace Γ b ⊆ ambientComponentImage Γ F z ∧
      ∀ c ∈ F, Disjoint (Classes.trace Γ b) (Classes.trace Γ c) := by
  let : DiscreteTopology E := wallEvenSL_discrete Π C hI hC hK hG z hZ
  let : IsCancelSMul E ℍ := wallEvenSL_free Π C hI hC hK hG z hZ
  let hED := WP.V5.Stage1.CoreCatalogue.even_finite_area Π C hI hC hK hG z hZ
    (pieceDomain_finite_area Γ hFinite F z hz)
  let B := completeBorderedGeometry E hED
  have hFront := selected_piece_frontier_nonempty Γ F z hz hF
  have hNC := selected_piece_not_isCyclic_of_finite_area_boundary Γ F hs hd z hz hFinite hFront
  obtain ⟨A,hA,A',hA',hAA',a,ell,hEll,ha,h₀,h₁,hMin,_,_⟩ :=
    exists_selected_piece_contact_arc Γ F hs hd z hz hNC hFront
  obtain ⟨d,hdF,p,hJ⟩ := hA.1
  obtain ⟨e,heF,q,hK'⟩ := hA'.1
  subst A
  subst A'
  obtain ⟨c,hc,b,hb,j,k,hj,hk,N,D,hN,hColl,hV,hE,hBudget,hPair⟩ :=
    selected_piece_contact_spine_advanced_frontier_length_with_returning_waist Γ F hs hd z hz
      hFinite d e hdF heF p q hA.2 hA'.2 hAA' a ha ell hEll h₀ h₁ hMin
  let Q := OriginalBD.borderedGeometry Γ F z hz hFinite hs hd
  have hMeasure : Q.surface.area univ = μ := canonicalArea_univ Π C hI hC
  have hAread := congrArg ENNReal.toReal (hMeasure.symm.trans Q.gauss_bonnet)
  rw [hArea,ENNReal.toReal_ofReal (by positivity)] at hAread
  have hEuler : Q.negativeEuler = 1 := by
    exact_mod_cast (show (Q.negativeEuler : ℝ) = 1 by nlinarith only [hAread,Real.pi_pos])
  let V := ConnectedComponents (boundary Π C)
  let : Finite V := finite_cut_boundary_components Γ F hs hd z hz
  have hVpos : 0 < Nat.card V := by
    obtain ⟨w,hw⟩ := hFront
    let : Nonempty V := ⟨ConnectedComponents.mk (boundaryProjection Π C hI hC ⟨w,hw⟩)⟩
    exact Nat.card_pos (α := V)
  have hVone : Nat.card V = 1 := by
    change Q.genus = 1 at hGenus
    change 0 < Q.boundaries at hVpos
    change Q.boundaries = 1
    have he := Q.euler_eq
    omega
  let : Subsingleton V := (Nat.card_eq_one_iff_unique.mp hVone).1
  let eqv := boundaryComponentsEquivPrimitive_of_boundaryCompact Π C hI hC hG hB
  have hSame : c = b := by
    obtain ⟨c',hc',rfl⟩ := (mem_seamClasses Π C hI hC hK hG z hZ hB c).mp hc
    obtain ⟨b',hb',rfl⟩ := (mem_seamClasses Π C hI hC hK hG z hZ hB b).mp hb
    have he : (⟨c',(mem_boundaryClasses Π C hI hC hG hB c').mp hc'⟩ :
        BoundaryPrimitiveClass Π C) = ⟨b',(mem_boundaryClasses Π C hI hC hG hB b').mp hb'⟩ :=
      eqv.symm.injective (Subsingleton.elim _ _)
    exact congrArg (fun t : BoundaryPrimitiveClass Π C =>
      promotePrimitiveClass Π C hI hC hK hG z hZ t.val) he
  let δ : Π := ⟨cutLiftGenerator Γ d p,
    cutLiftGenerator_mem_pieceGroup Γ F hs hd z hz d hdF p hA.2⟩
  let P := liftFrame Γ d p
  have hP : range (conjugateAxis P) ⊆ frontier C := by
    change range (conjugateAxis (liftFrame Γ d p)) ⊆ frontier C
    rw [← axisLift_eq_normalized]
    exact hA.2
  have hδ (s : ℝ) : (δ : SL(2, ℝ)) • conjugateAxis P s ∈ range (conjugateAxis P) := by
    have he : range (conjugateAxis P) = range (cutLiftAxis Γ d p) :=
      (axisLift_eq_normalized Γ d p).symm.trans (cutLiftAxis_range Γ d p).symm
    obtain ⟨t,ht⟩ := he ▸ mem_range_self (f := conjugateAxis P) s
    rw [he,← ht]
    change (cutLiftGenerator Γ d p : SL(2, ℝ)) • cutLiftAxis Γ d p t ∈ _
    rw [cutLiftGenerator_translates]
    exact mem_range_self _
  obtain ⟨x,hx,β,hPath,hLocal,hSub,hβ,hNot,hSimple⟩ :=
    actual_selected_torus_new_essential_frontier_from_contact_spine Γ F hs hd z hz hFinite hArea
      hGenus P hP δ hδ _ _ hA hA' hAA' a ha ell hEll h₀ h₁ hMin
      c b hc hb j k hj hk N D hN hColl hV hE (hPair hSame)
  obtain ⟨v,hv,hLen,hSimple',hTrace,hAway⟩ :=
    original_simple_cuff_length_of_doubled_essential_frontier Γ F hs hd z hz hFinite
      N D x hx β hPath hLocal hSub hβ hNot hSimple
  refine ⟨v,hv,?_,hSimple',hTrace,hAway⟩
  have hOne := Finset.single_le_sum
    (fun t _ => ((B).curves.representative t).period_pos.le) hβ
  rw [hLen]
  exact (hOne.trans hBudget).trans (by linarith only [hOld d hdF,hOld e heF])

end

end WP.Geometry.HyperbolicModel.FiniteCut
