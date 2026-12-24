import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPSideContactSum
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPPhysicalSideReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPAllCuffsSeparating

/-! The period pairing on every original quotient tile contracts the
literal physical FN twist against the original physical cuff length. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter
open scoped UpperHalfPlane MatrixGroups Topology BigOperators ContDiff
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CutTree WP.V5.Stage1.CuspFourier
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan
open WP.V5.Local.ConformalWitness.CuspDiskFamily (isParabolicPSL_conjugate_iff)
open WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding OpeningHead

variable {s : Shape} {x : Coordinates s} (hx : StrictAdmissible 0 s x)
  [inst : ∀ y : Coordinates s, Fintype (Vertex (.inl ⟨s, y⟩))]
  (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) (o : Fin (s.numLeaves + 2))

local notation "S" => R.val.cusps
local notation "Γ" => (openingOldReference R.val).val
local notation "Cell" => ActualOriginQuotientFanCell S o
local notation "Contact[" a "]" => ActualOriginAxialBaseWallContacts S o a

private theorem original_based_shape_holonomy (d : Deck Γ) :
    (actualFiniteCommonShapeNativeMarkedRepresentation hx hx R R).val.hom d = (d : PSL2) := by
  let E := actualFiniteShapeWordEquiv x R.val
  have he := actual_finite_common_shape_representation_word x x R.val R.val (E.symm d)
  rw [E.apply_symm_apply] at he
  exact he

private theorem exact_actual_cusp_word_parabolic
    (j : Fin (s.numLeaves + 2)) (b : FreeGroup (LeafIndex s)) :
    IsParabolicPSL (actualFiniteShapeWordEquiv x R.val
      (b * actualFiniteShapePeripheralWord R.val j * b⁻¹) : PSL2) := by
  let E := actualFiniteShapeWordEquiv x R.val
  have h := E.apply_symm_apply ((S).peripheral.generator j)
  change E (actualFiniteShapePeripheralWord R.val j) = _ at h
  change IsParabolicPSL (E (b * actualFiniteShapePeripheralWord R.val j * b⁻¹) : PSL2)
  simp only [map_mul,map_inv,h,Subgroup.coe_mul,Subgroup.coe_inv]
  exact (isParabolicPSL_conjugate_iff _ _).mpr ((S).peripheral.parabolic j)

private theorem actual_side_vertex_poles_distinct (t : Cell) (k : Fin 3) :
    actualOriginQuotientFanVertex S o t k ≠ actualOriginQuotientFanVertex S o t (k + 1) := by
  have h := (actual_origin_lifted_fan_vertex_geometry S o (t,1)).2
  rw [actual_origin_lifted_base_vertex_eq,actual_origin_lifted_base_vertex_eq,
    actual_origin_lifted_base_vertex_eq] at h
  intro he
  fin_cases k
  · change actualOriginQuotientFanVertex S o t 0 = actualOriginQuotientFanVertex S o t 1 at he
    rw [he] at h
    simp [orient,cross] at h
  · change actualOriginQuotientFanVertex S o t 1 = actualOriginQuotientFanVertex S o t 2 at he
    rw [he] at h
    simp only [orient,cross,Complex.sub_re,Complex.sub_im] at h
    linarith only [h]
  · change actualOriginQuotientFanVertex S o t 2 = actualOriginQuotientFanVertex S o t 0 at he
    rw [he] at h
    simp [orient,cross] at h

set_option maxHeartbeats 2000000 in
-- The exact physical pairing uses the transported marked path for all original cusp words.
/-- A literal physical twist path in the original finite relative variables
contracts the full true fan pairing against the marked physical length. -/
theorem actual_finite_wp_physical_cuff_pairing_of_twist_path
    (hf : let _ := (S).discrete; let _ := (S).free;
      WP.Geometry.HyperbolicModel.OrbitSurface.area (S).lift.group univ ≠ ⊤)
    [Fintype Cell]
    (a₀ : PSLAxis Γ) (D₀ : CutSides a₀)
    (hSimple : InjOn (projection Γ ∘ a₀.axis) (Ico 0 a₀.period))
    (hSep : SeparatingPresentation.{0} D₀) [Finite Contact[a₀]]
    (σ : ℝ → Representation (openingOldReference R.val)) (A : SL(2, ℝ)) (Q : ℝ → SL(2, ℝ))
    (u : ℝ → Coordinates s)
    (hTw : ∀ r, SeparatingTwistRelation D₀
      (actualFiniteCommonShapeNativeMarkedRepresentation hx hx R R).val (σ r) A r)
    (hNear : ∀ᶠ t in 𝓝 0, ∀ w : FreeGroup (LeafIndex s),
      (project (Q t))⁻¹ * (σ t).hom (actualFiniteShapeWordEquiv x R.val w) * project (Q t) =
        project (actualFiniteShapeRelativeWordSL s (u t) w))
    (γ : (S).lift.group) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hγWord : (S).lift.equivalence γ = a₀.deck) :
    let c := (actualFiniteShapeWordEquiv x R.val).symm a₀.deck
    ∃ (a : Cell → Fin 3 → Fin (s.numLeaves + 2))
      (b : Cell → Fin 3 → FreeGroup (LeafIndex s)) (ε : ℝ),
      (ε = 1 ∨ ε = -1) ∧
      (∀ t k, originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val (a t k) (b t k) 1) =
        actualOriginQuotientFanVertex S o t k) ∧
      let w (t : Cell) (k : Fin 3) :=
        b t k * actualFiniteShapePeripheralWord R.val (a t k) * (b t k)⁻¹
      let variation (f : ℝ → Coordinates s) (t : Cell) (k : Fin 3) :=
        deriv (fun r => actualFiniteShapeUnitLogLambda s (f r) (w t k) (w t (k + 1))) 0
      ∀ (Y : ℝ → {y : Coordinates s // StrictAdmissible 0 s y})
        (_T : ∀ t, ActualFiniteNormalizedRealization ⟨⟨s, (Y t).val⟩, (Y t).property⟩)
        (z : ℝ → Coordinates s), ContDiffAt ℝ 1 z 0 →
        z 0 = bcFiniteForestLogLambdaRatios s x →
        (∀ᶠ t in 𝓝 0, z t = bcFiniteForestLogLambdaRatios s (Y t).val) →
        ∃ dl : ℝ, HasDerivAt
          (fun t => physicalLength (project (actualFiniteShapeRelativeWordSL s (z t) c))) dl 0 ∧
          ∑ t, actualOriginCyclicLogLambdaPair (variation u t) (variation z t) = -ε * dl := by
  intro c
  classical
  let base := actualFiniteCommonShapeNativeMarkedRepresentation hx hx R R
  let _ : Fintype Contact[a₀] := Fintype.ofFinite _
  let Cut := fun _ : Fin 1 => a₀
  let E := actualFiniteShapeWordEquiv x R.val
  obtain ⟨ε,hε,hSide⟩ := exists_actual_origin_wp_side_contact_sum S o a₀ D₀ hSimple base.val
    (original_based_shape_holonomy hx R) σ A hSep hTw γ hγ hγWord
  obtain ⟨j₀,b₀,_,_,_,_,_,_,_,_,_,_,hRows₀,_,_⟩ :=
    actual_finite_shape_complete_cuff_pairing hx R o hf a₀ γ hγ hγWord
      (fun _ => ⟨x,hx⟩) (fun _ => R) (fun _ => bcFiniteForestLogLambdaRatios s x)
      contDiffAt_const rfl (Eventually.of_forall fun _ => rfl) ε
  refine ⟨j₀,b₀,ε,hε,hRows₀,?_⟩
  intro w variation Y T z hz hBase hZ
  obtain ⟨j,b,rates,dl,N,ι,C,rotation,P,hC,hP,hRates,hRows,hDeriv,hPair⟩ :=
    actual_finite_shape_complete_cuff_pairing hx R o hf a₀ γ hγ hγWord Y T z hz hBase hZ ε
  let W (t : Cell) (k : Fin 3) :=
    b t k * actualFiniteShapePeripheralWord R.val (j t k) * (b t k)⁻¹
  let M (t : Cell) (k : Fin 3) := actualFiniteShapeUnitCuspAxialRow R.val (j t k) (b t k) 1
  let S₀ (l : Contact[a₀]) := C (ι.symm l)
  let p (l : Contact[a₀]) (k : Fin 3) := P (ι.symm l) (k - rotation (ι.symm l))
  have hS₀ (l : Contact[a₀]) : l.val = ((S₀ l).1,
    orderedLiftedWall Γ Cut 0 ((S).lift.equivalence (S₀ l).2⁻¹)) := by
    simpa only [S₀,Equiv.apply_symm_apply] using hC (ι.symm l)
  have hp (l : Contact[a₀]) (k : Fin 3) : kleinAction
      (Matrix.SpecialLinearGroup.mapGL ℝ (conjugator (γ : SL(2, ℝ)) hγ))
      (finiteKleinIdeal (p l k)) = actualOriginLiftedFanVertex S o (S₀ l) k := by
    simpa only [S₀,p,sub_add_cancel] using hP (ι.symm l) (k - rotation (ι.symm l))
  have hRate (l : Contact[a₀]) (k : Fin 3) :
      rates l k = actualOriginCoorientedCrossingRate ε (p l k) (p l (k + 1)) := by
    have he : k - rotation (ι.symm l) + 1 = (k + 1) - rotation (ι.symm l) := by abel
    simpa only [p,Equiv.apply_symm_apply,sub_add_cancel,he] using
      hRates (ι.symm l) (k - rotation (ι.symm l))
  have hNorm (t : Cell) (k : Fin 3) : project (M t k) * (E (W t k) : PSL2) *
      (project (M t k))⁻¹ = project (unipotent 1) := by
    have h := actual_finite_shape_unit_cusp_axial_row_normalizes hx hx R R (j t k) (b t k) 1
    simpa only [actualFiniteShapeAxialWord,inv_one,one_mul,mul_one,
      actual_finite_shape_relative_word_projects s x hx R.val,M,W,E] using h
  have hPar (t : Cell) (k : Fin 3) : IsParabolicPSL (E (W t k) : PSL2) :=
    exact_actual_cusp_word_parabolic hx R (j t k) (b t k)
  have hMove (t : Cell) (k : Fin 3) : ∃ M' : ℝ → SL(2, ℝ),
      ∀ r, project (M' r) * (σ r).hom (E (W t k)) * (project (M' r))⁻¹ =
        project (unipotent 1) := by
    obtain ⟨v,hv,_,_⟩ := actual_origin_wp_cusp_row_cut_chamber S a₀ (E (W t k))
      (hPar t k) (M t k) (hNorm t k)
    apply exists_actual_origin_wp_twist_normalized_row a₀ D₀ hSimple base.val
      σ A hSep hTw (E (W t k)) v hv (M t k)
    rw [original_based_shape_holonomy hx R]
    exact hNorm t k
  choose M' hM' using hMove
  let uRate (t : Cell) (k : Fin 3) :=
    ∑ l ∈ Finset.univ.filter (fun l : Contact[a₀] => l.val.1 = t), rates l k
  have hD (t : Cell) (k : Fin 3) : HasDerivAt
      (fun r => actualFiniteShapeUnitLogLambda s (u r) (W t k) (W t (k + 1))) (uRate t k) 0 := by
    have hNe : originKleinPole (M t k) ≠ originKleinPole (M t (k + 1)) := by
      rw [hRows t k,hRows t (k + 1)]
      exact actual_side_vertex_poles_distinct hx R o t k
    have hD := hSide S₀ p hS₀ hp t k (E (W t k)) (E (W t (k + 1))) (hPar t k)
      (hPar t (k + 1)) (M t k) (M t (k + 1)) (hNorm t k) (hNorm t (k + 1))
      (hRows t k) (hRows t (k + 1)) hNe (M' t k) (M' t (k + 1)) (hM' t k) (hM' t (k + 1))
    simp_rw [←hRate] at hD
    apply hD.congr_of_eventuallyEq
    exact actual_finite_wp_side_lambda_of_marked_path u (W t k) (W t (k + 1)) Q
      (M' t k) (M' t (k + 1)) (fun r => (σ r).hom (E (W t k)))
      (fun r => (σ r).hom (E (W t (k + 1)))) (hNear.mono fun _ he => he _)
      (hNear.mono fun _ he => he _) (hM' t k) (hM' t (k + 1))
  refine ⟨dl,?_,?_⟩
  · simpa only [c,hγWord] using hDeriv
  · let W₀ (t : Cell) (k : Fin 3) :=
      b₀ t k * actualFiniteShapePeripheralWord R.val (j₀ t k) * (b₀ t k)⁻¹
    have hW (t : Cell) (k : Fin 3) : W₀ t k = W t k :=
      actual_finite_shape_translated_words_eq_of_shared_cusp hx R (j₀ t k) (j t k)
        (b₀ t k) (b t k) ((hRows₀ t k).trans (hRows t k).symm)
    change ∑ t, actualOriginCyclicLogLambdaPair
      (fun k => deriv (fun r => actualFiniteShapeUnitLogLambda s (u r) (W₀ t k) (W₀ t (k + 1))) 0)
      (fun k => deriv
        (fun r => actualFiniteShapeUnitLogLambda s (z r) (W₀ t k) (W₀ t (k + 1))) 0) = _
    simp_rw [hW,(hD _ _).deriv]
    exact hPair


/-- The actual marked centered FN chart provides a true physical twist
for the geometric fan contraction at every original strict variation. -/
theorem actual_finite_wp_physical_cuff_pairing
    (hf : let _ := (S).discrete; let _ := (S).free;
      WP.Geometry.HyperbolicModel.OrbitSurface.area (S).lift.group univ ≠ ⊤)
    [Fintype Cell]
    {D : ReferencePants (openingOldReference R.val) (S).peripheral 0}
    (F : ClassicalFNCoordinates D) (i : Fin (pantsDimension 0 (s.numLeaves + 2)))
    [Finite Contact[D.axis i]]
    (γ : (S).lift.group) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hγWord : (S).lift.equivalence γ = (D.axis i).deck) :
    let base := actualFiniteCommonShapeNativeMarkedRepresentation hx hx R R
    let c := (actualFiniteShapeWordEquiv x R.val).symm ((D.axis i).deck)
    ∃ (u : ℝ → Coordinates s) (a : Cell → Fin 3 → Fin (s.numLeaves + 2))
      (b : Cell → Fin 3 → FreeGroup (LeafIndex s)) (ε : ℝ),
      (ε = 1 ∨ ε = -1) ∧ u 0 = bcFiniteForestLogLambdaRatios s x ∧ ContDiffAt ℝ 1 u 0 ∧
      (∀ t k, originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val (a t k) (b t k) 1) =
        actualOriginQuotientFanVertex S o t k) ∧
      let w (t : Cell) (k : Fin 3) :=
        b t k * actualFiniteShapePeripheralWord R.val (a t k) * (b t k)⁻¹
      let variation (f : ℝ → Coordinates s) (t : Cell) (k : Fin 3) :=
        deriv (fun r => actualFiniteShapeUnitLogLambda s (f r) (w t k) (w t (k + 1))) 0
      (∀ᶠ r in 𝓝 0, ∃ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
        (R' : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
        u r = bcFiniteForestLogLambdaRatios s y ∧
        (F.chart (toMarkedClass
          (actualFiniteCommonShapeNativeMarkedRepresentation hx hy R R'))).val =
          ((F.chart (toMarkedClass base)).val.1,
            fun j => (F.chart (toMarkedClass base)).val.2 j + if j = i then r else 0)) ∧
      ∀ (Y : ℝ → {y : Coordinates s // StrictAdmissible 0 s y})
        (_T : ∀ t, ActualFiniteNormalizedRealization ⟨⟨s, (Y t).val⟩, (Y t).property⟩)
        (z : ℝ → Coordinates s), ContDiffAt ℝ 1 z 0 →
        z 0 = bcFiniteForestLogLambdaRatios s x →
        (∀ᶠ t in 𝓝 0, z t = bcFiniteForestLogLambdaRatios s (Y t).val) →
        ∃ dl : ℝ, HasDerivAt
          (fun t => physicalLength (project (actualFiniteShapeRelativeWordSL s (z t) c))) dl 0 ∧
          ∑ t, actualOriginCyclicLogLambdaPair (variation u t) (variation z t) = -ε * dl := by
  intro base c
  have hSep := actual_finite_wp_reference_cuff_separating x hx R D i
  obtain ⟨σ,A,Q,u,Y',T',hTw,hChart,hU,hu,_,_,hNear⟩ :=
    exists_actual_finite_wp_separating_twist_path x hx R F i hSep
  obtain ⟨j,b,ε,hε,hPoles,hPair⟩ :=
    actual_finite_wp_physical_cuff_pairing_of_twist_path hx R o hf (D.axis i) (D.sides i)
      (D.simple i) hSep (fun t => (σ t).val) A Q u hTw (hNear.mono fun _ h => h.2.2) γ hγ hγWord
  refine ⟨u,j,b,ε,hε,hU,hu,hPoles,?_,hPair⟩
  filter_upwards [hNear] with r hr
  refine ⟨(Y' r).val,(Y' r).property,T' r,hr.1,?_⟩
  rw [←hr.2.1,hChart]

end WP.V5.Brownian.BC.FiniteForestGeometry
