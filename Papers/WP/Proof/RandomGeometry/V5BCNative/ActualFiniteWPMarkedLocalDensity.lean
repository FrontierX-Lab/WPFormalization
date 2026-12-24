import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPFNMarkedMeasure
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-! The exact marked WP measure on a physical FN chart piece becomes
the intrinsic Lebesgue measure with its original cubic normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped ENNReal Topology
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements
open WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common

local notation "I(" g ", " n ")" => Fin (pantsDimension g n)
local notation "FlatFN(" g ", " n ")" => ((I(g, n) ⊕ I(g, n)) → ℝ)
local notation "FlatBC(" s ")" => ((Fin 2 × Fin (BinaryTree.numNodes s)) → ℝ)

private theorem actual_marked_chart_inverse_eventually_eq {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (H K : OpenPartialHomeomorph X Y)
    (hHK : (H : X → Y) = K) {x : X} (hH : x ∈ H.source) (hK : x ∈ K.source) :
    (H.symm : Y → X) =ᶠ[𝓝 (H x)] K.symm := by
  have ht : H x ∈ H.target := H.map_source hH
  have hk : H x ∈ K.target := hHK ▸ K.map_source hK
  have hH' : ∀ᶠ y in 𝓝 (H x), y ∈ H.target := H.open_target.mem_nhds ht
  have hK' : ∀ᶠ y in 𝓝 (H x), y ∈ K.target := K.open_target.mem_nhds hk
  have hKx : K.symm (H x) = x := by rw [hHK,K.left_inv hK]
  have hs : ∀ᶠ y in 𝓝 (H x), K.symm y ∈ H.source :=
    (K.continuousAt_symm hk).eventually (by rw [hKx]; exact H.open_source.mem_nhds hH)
  filter_upwards [hH',hK',hs] with y hy hy' hs
  apply H.injOn (H.map_target hy) hs
  exact (H.right_inv hy).trans (by rw [hHK,K.right_inv hy'])

set_option maxHeartbeats 1600000 in
-- Derivative columns, marked volume, and the actual partial inverse share the same open region.
/-- Original marked FN measure on a measurable open physical chart piece
pushes forward to exactly the constant cubic multiple of Lebesgue measure. -/
theorem actual_finite_wp_marked_local_density {R : CofiniteSurfaceGroup} {g n : ℕ}
    {P : PeripheralSystem R.val n} {D : ReferencePants R P g} (F : ClassicalFNCoordinates D)
    (s : Shape) (e : (I(g, n) ⊕ I(g, n)) ≃ Fin 2 × Fin s.numNodes)
    (H : OpenPartialHomeomorph FlatBC(s) (FNCoordinateSpace g n))
    (O : Set FlatBC(s)) (hO : IsOpen O) (hHO : O ⊆ H.source)
    (hPos : ∀ z ∈ O, ∀ i, 0 < (H z).1 i)
    (hPoint : ∀ z ∈ O,
      ∃ (K : OpenPartialHomeomorph FlatBC(s) (FNCoordinateSpace g n))
        (G : FlatBC(s) ≃L[ℝ] FNCoordinateSpace g n)
        (V : I(g, n) → FlatBC(s)) (ε : I(g, n) → ℝ),
        (H : FlatBC(s) → FNCoordinateSpace g n) = K ∧ z ∈ K.source ∧
        HasStrictFDerivAt K.symm (G.symm : FNCoordinateSpace g n →L[ℝ] FlatBC(s)) (H z) ∧
        (∀ i, (ε i = 1 ∨ ε i = -1) ∧ G (V i) = (0, Pi.single i 1)) ∧
        ∀ i v, (actualOriginLogLambdaMatrix (Fin s.numNodes)).toBilin' (V i) v =
          -ε i * (G v).1 i) :
    let U := {m : MarkedClass P | (F.chart m).val ∈ H '' O}
    ((markedFNMeasure F).restrict U).map (fun m => H.symm (F.chart m).val) =
      (2 : ℝ≥0∞)^s.numNodes • volume.restrict O := by
  intro U
  classical
  let T := ContinuousLinearEquiv.sumPiEquivProdPi ℝ (I(g, n)) (I(g, n))
    (fun _ => ℝ)
  let J := ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin 2 × Fin s.numNodes => ℝ) e
  let f₀ := actualOriginMarkedFNFlat F
  let V := T ⁻¹' (H '' O)
  have hImageOpen : IsOpen (H '' O) := (H.isOpen_image_iff_of_subset_source hHO).2 hO
  have hV : IsOpen V := hImageOpen.preimage T.continuous
  have hMap (x : FlatFN(g, n)) (hx : x ∈ V) : T x ∈ H.target := by
    obtain ⟨z,hz,he⟩ := hx
    rw [←he]
    exact H.map_source (hHO hz)
  have hFlat (m : MarkedClass P) : T (f₀ m) = (F.chart m).val :=
    T.apply_symm_apply _
  have hFV : f₀ ⁻¹' V = U := by
    ext m
    change T (f₀ m) ∈ H '' O ↔ (F.chart m).val ∈ H '' O
    rw [hFlat]
  have hPositive (x : FlatFN(g, n)) (hx : x ∈ V) (i : I(g, n)) : 0 < x (.inl i) := by
    obtain ⟨z,hz,he⟩ := hx
    change 0 < (T x).1 i
    rw [←he]
    exact hPos z hz i
  let f₁ := J.symm ∘ H.symm ∘ T
  let f := V.piecewise f₁ (fun _ => 0)
  have hf₁ : ContinuousOn f₁ V :=
    J.symm.continuous.comp_continuousOn (H.symm.continuousOn.comp
      T.continuous.continuousOn hMap)
  have hf : Measurable f := hf₁.measurable_piecewise continuous_const.continuousOn hV.measurableSet
  have hfEq (x : FlatFN(g, n)) (hx : x ∈ V) : f x = f₁ x :=
    Set.piecewise_eq_of_mem V f₁ (fun _ => 0) hx
  have hi : InjOn f V := by
    intro x hx y hy he
    rw [hfEq x hx,hfEq y hy] at he
    change J.symm (H.symm (T x)) = J.symm (H.symm (T y)) at he
    exact T.injective (H.symm.injOn (hMap x hx) (hMap y hy) (J.symm.injective he))
  have hDeriv (x : FlatFN(g, n)) (hx : x ∈ V) :
      ∃ (G : FlatBC(s) ≃L[ℝ] FNCoordinateSpace g n)
        (W : I(g, n) → FlatBC(s)) (ε : I(g, n) → ℝ),
        HasStrictFDerivAt H.symm (G.symm : FNCoordinateSpace g n →L[ℝ] FlatBC(s)) (T x) ∧
        (∀ i, (ε i = 1 ∨ ε i = -1) ∧ G (W i) = (0, Pi.single i 1)) ∧
        ∀ i v, (actualOriginLogLambdaMatrix (Fin s.numNodes)).toBilin' (W i) v =
          -ε i * (G v).1 i := by
    obtain ⟨z,hz,he⟩ := hx
    obtain ⟨K,G,W,ε,hHK,hK,hD,hW,hPair⟩ := hPoint z hz
    exact ⟨G,W,ε,he ▸ hD.congr_of_eventuallyEq
      ((actual_marked_chart_inverse_eventually_eq H K hHK (hHO hz) hK).symm),hW,hPair⟩
  choose G₀ W₀ ε₀ hD₀ hW₀ hPair₀ using hDeriv
  let G (x : FlatFN(g, n)) := if h : x ∈ V then G₀ x h else J.symm.trans T
  let W (x : FlatFN(g, n)) := if h : x ∈ V then W₀ x h else fun _ => 0
  let ε (x : FlatFN(g, n)) := if h : x ∈ V then ε₀ x h else fun _ => 1
  let A (x : FlatFN(g, n)) : FlatFN(g, n) →L[ℝ] FlatFN(g, n) :=
    (J.symm : FlatBC(s) →L[ℝ] FlatFN(g, n)).comp
      (((G x).symm : FNCoordinateSpace g n →L[ℝ] FlatBC(s)).comp T.toContinuousLinearMap)
  have hA (x : FlatFN(g, n)) (hx : x ∈ V) : HasFDerivWithinAt f (A x) V x := by
    have hD : HasStrictFDerivAt H.symm
        ((G x).symm : FNCoordinateSpace g n →L[ℝ] FlatBC(s)) (T x) := by
      simpa only [G,dite_eq_left hx] using hD₀ x hx
    have hD' : HasStrictFDerivAt f₁ (A x) x :=
      J.symm.hasStrictFDerivAt.comp x (hD.comp x T.hasStrictFDerivAt)
    apply (hD'.congr_of_eventuallyEq ?_).hasFDerivAt.hasFDerivWithinAt
    filter_upwards [hV.mem_nhds hx] with y hy
    exact (hfEq y hy).symm
  have hColumn (x : FlatFN(g, n)) (_ : x ∈ V) (a b : I(g, n) ⊕ I(g, n)) :
      A x (Pi.single b 1) a = (G x).symm (actualMarkedFNUnitColumn b) (e a) := by
    have he (b : I(g, n) ⊕ I(g, n)) : T (Pi.single b 1) = actualMarkedFNUnitColumn b := by
      cases b with
      | inl i =>
        apply Prod.ext <;> funext j <;>
          simp [T,actualMarkedFNUnitColumn,ContinuousLinearEquiv.sumPiEquivProdPi,Pi.single_apply]
      | inr i =>
        apply Prod.ext <;> funext j <;>
          simp [T,actualMarkedFNUnitColumn,ContinuousLinearEquiv.sumPiEquivProdPi,Pi.single_apply]
    change J.symm ((G x).symm (T (Pi.single b 1))) a = _
    rw [he]
    rfl
  have hDensity := actual_finite_wp_marked_fn_chart_pushforward_of_cuffs F s e V
    hV.measurableSet hPositive f hf hi A hA G hColumn W ε
    (fun x hx => by simpa only [W,ε,G,dite_eq_left hx] using hW₀ x hx)
    (fun x hx => by simpa only [W,ε,G,dite_eq_left hx] using hPair₀ x hx)
  have hVImage : f '' V = J.symm '' O := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hx' := hx
      obtain ⟨z,hz,he⟩ := hx'
      refine ⟨z,hz,?_⟩
      rw [hfEq x hx]
      change J.symm z = J.symm (H.symm (T x))
      rw [←he,H.left_inv (hHO hz)]
    · rintro ⟨z,hz,rfl⟩
      refine ⟨T.symm (H z),?_,?_⟩
      · change T (T.symm (H z)) ∈ H '' O
        rw [T.apply_symm_apply]
        exact ⟨z,hz,rfl⟩
      · have hx : T.symm (H z) ∈ V := by
          change T (T.symm (H z)) ∈ H '' O
          rw [T.apply_symm_apply]
          exact ⟨z,hz,rfl⟩
        simp [f,hx,f₁,H.left_inv (hHO hz)]
  rw [hFV,hVImage] at hDensity
  have hJ : MeasurePreserving J volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin 2 × Fin s.numNodes => ℝ) e
  have hO' : J.symm '' O = J ⁻¹' O := J.symm.toEquiv.image_eq_preimage_symm _
  have hOut := congrArg (Measure.map J) hDensity
  rw [Measure.map_smul _ hJ.measurable.aemeasurable,hO',
    ←Measure.restrict_map hJ.measurable hO.measurableSet,hJ.map_eq,
    Measure.map_map hJ.measurable (hf.comp
      (measurableEmbedding_actual_origin_marked_fn_flat F).measurable)] at hOut
  refine (Measure.map_congr ?_).trans hOut
  have hU : MeasurableSet U := hFV ▸ (measurableEmbedding_actual_origin_marked_fn_flat F).measurable
    hV.measurableSet
  filter_upwards [ae_restrict_mem hU] with m hm
  have hVm : f₀ m ∈ V := by rw [←hFV] at hm; exact hm
  change H.symm (F.chart m).val = J (f (f₀ m))
  rw [show f (f₀ m) = f₁ (f₀ m) from Set.piecewise_eq_of_mem V f₁ (fun _ => 0) hVm]
  change H.symm (F.chart m).val = J (J.symm (H.symm (T (f₀ m))))
  rw [J.apply_symm_apply,hFlat]

end WP.V5.Brownian.BC.FiniteForestGeometry
