import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCuspTerminalData
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCuspMotionSequence
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicTerminalAssembly
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiPlacement
import Papers.WP.Proof.Local.ConformalWitness.ParabolicLoops.SimplePrimitive
import Papers.WP.Proof.Geometry.HyperbolicPositiveLength

/-! The original cut placement for one peripheral contour and its actual
cusp compression, with no geodesic wall contributed by that contour. -/

noncomputable section
set_option autoImplicit false
open Filter Function Set Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive
open WP.Geometry.HyperbolicModel.FreeLoops
open WP.V5.Local.ConformalWitness.ParabolicLoops

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ
local notation "X" => Space Γ C

include hf hs hd hz in
/-- A single original regular contour written in the actual cusp frame
satisfies the full original terminal placement interface at the empty
selected wall. -/
theorem finiteCut_terminalPlacement_of_single_cusp_contour_with_original_lift
    (D : Set X) (f : ClosedLoop X) (hFront : frontier D = f.trace)
    (c : ParabolicCuspClass Γ) (g : Γ)
    (hg : g = (cuspClassPrimitive Γ c).val ∨ g = (cuspClassPrimitive Γ c).val⁻¹)
    (q : ℝ → ℍ)
    (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hReg : ∀ t, deriv (fun s => (q s : ℂ)) t ≠ 0)
    (hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1))
    (hDeck : ∀ t, q (t + 1) = g • q t)
    (hProj : ∀ t : unitInterval, π (q t.val) = (f.map t).val)
    (hInterior : ∀ t, π (q t) ∈ interior (imageDomain Γ C)) :
    Nonempty (CutTerminalPlacement D (fun _ : Fin 1 => f) ∅) := by
  classical
  let γ := cuspClassPrimitive Γ c
  let P := cuspClassFrame Γ c
  let L := cuspClassShift Γ c
  have hL : L ≠ 0 := cuspClassShift_ne_zero Γ c
  have hForm := cuspClassFrame_form Γ c
  obtain ⟨shift, hShift, hGPrim, hGForm, hRegionEq, hCutEq⟩ :
      ∃ shift : ℝ, shift ≠ 0 ∧ g ∈ primitiveParabolics Γ ∧
        (inFrame P g.val = unipotent shift ∨ inFrame P g.val = -unipotent shift) ∧
        (∀ e, cuspRegion Γ e g = cuspRegion Γ e γ.val) ∧
        (∀ e, cuspCutHeight shift e = cuspCutHeight L e) := by
    rcases hg with he | he
    · rw [he]
      exact ⟨L, hL, γ.property, hForm, (fun _ => rfl), (fun _ => rfl)⟩
    · rw [he]
      have hInv : γ.val⁻¹ ∈ primitiveParabolics Γ := by
        refine ⟨inv_ne_one.mpr γ.property.1, ?_, primitive_inverse γ.val γ.property.2.2⟩
        rw [Subgroup.coe_inv, Axial.Uniqueness.trace_inv]
        exact γ.property.2.1
      have hGForm := original_cusp_frame_inverse P γ.val.val L hForm
      refine ⟨-L, neg_ne_zero.mpr hL, hInv, hGForm, ?_, ?_⟩
      · intro e
        change OrbitSurface.projection Γ '' displacementRegion γ.val.val⁻¹ e =
          OrbitSurface.projection Γ '' displacementRegion γ.val.val e
        rw [displacementRegion_inv]
      · intro e
        simp [cuspCutHeight, abs_neg]
  let e₀ := finiteCutCuspDepth Δ F z hz / 2
  have he₀ : 0 < e₀ := half_pos (finiteCutCuspDepth_pos Δ F z hz)
  have hSmall : e₀ < 1 / 4 := by
    dsimp [e₀]
    linarith [finiteCutCuspDepth_lt_quarter Δ F z hz]
  have hInside : cuspRegion Γ e₀ γ.val ⊆ interior (imageDomain Γ C) := by
    rw [← cuspClassRegionAt_representative]
    rw [← componentOrbitImage_eq_domain_interior Δ F z hz]
    exact subset_closure.trans (finiteCut_closed_cusp_inside Δ F z hz c)
  let fixed : Empty → ClosedLoop (OrbitSurface Γ) := Empty.elim
  obtain ⟨H, A, w₀, hH, hMove₀, hWDeck₀, hSmooth₀, _, _, hRange₀, _⟩ :=
    exists_actual_original_signed_deep_cusp_placement Δ F z hz g hGPrim P shift hShift hGForm
      e₀ he₀ hSmall ((hRegionEq e₀).symm ▸ hInside) q hq hReg hSimple hDeck hInterior
      fixed (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
      (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
  let e (k : ℕ) := e₀ * (1/2 : ℝ)^k
  have hBase : (0 : ℝ) < 1/2 := by norm_num
  have hBaseLe : (1/2 : ℝ) ≤ 1 := by norm_num
  have he (k : ℕ) : 0 < e k ∧ e k ≤ e₀ := by
    refine ⟨mul_pos he₀ (pow_pos hBase k), ?_⟩
    exact mul_le_of_le_one_right he₀.le (pow_le_one₀ hBase.le hBaseLe)
  have hAnti : Antitone e := fun k l hkl =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hBase.le hBaseLe hkl) he₀.le
  have hZero : Tendsto e atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hBase.le (by norm_num)).const_mul e₀
    simpa only [mul_zero] using h
  let cut (k : ℕ) := cuspCutHeight L (e k)
  let h (k : ℕ) := H + cut k - cut 0
  let region (k : ℕ) := closure (cuspClassRegionAt Γ (e k) c)
  let d := originalCuspSecantChart P false
  let θ (t : ℝ) := (d (w₀ t)).re
  let w (k : ℕ) (t : ℝ) := P • logHeightPoint (h k) (θ t)
  have hFirst (i : Fin 1) : cuspCutHeight (cuspClassShift Γ c) (e 0) < H := by
    simpa only [e, pow_zero, mul_one, hCutEq] using hH
  obtain ⟨push, hHeight, hClosed, hRegionAnti, hEmpty, hHere, hFixed, hPush⟩ :=
    finiteCut_cusp_horocycle_compression_sequence Δ F z hz c e he hAnti hZero
      (fun _ : Fin 1 => H) (fun _ => 0) (fun _ => 1)
      (fun i j _ => Subsingleton.elim i j) hFirst (fun _ => Or.inl rfl)
  have hLogHeight (r s : ℝ) : logHeightPoint r s = ambientCuspUpper 0 (-r, s) := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [logHeightPoint, ambientCuspUpper]
  have hChartPoint (r s : ℝ) : d (P • logHeightPoint r s) = ⟨s, r⟩ := by
    rw [hLogHeight, originalCuspSecantChart_point]
    simp
  have hInitialW (t : ℝ) : w 0 t = w₀ t := by
    have hMem : w₀ t ∈ range (fun s : ℝ => P • ambientCuspUpper 0 (-H, s)) :=
      hRange₀.subset (mem_range_self t)
    obtain ⟨s, hs⟩ := hMem
    have hPt : w₀ t = P • logHeightPoint H s :=
      hs.symm.trans (congrArg (P • ·) (hLogHeight H s).symm)
    change P • logHeightPoint (h 0) (d (w₀ t)).re = w₀ t
    have h0 : h 0 = H := by simp [h]
    rw [h0, hPt, hChartPoint]
  have hθSmooth : ContDiff ℝ ∞ (Complex.reCLM ∘ (⇑d ∘ w₀)) :=
    Complex.reCLM.contDiff.comp (originalCuspSecantChart_contDiff_curve P false w₀ hSmooth₀)
  have hθ : ContDiff ℝ ∞ θ := hθSmooth
  have hw (k : ℕ) : ContDiff ℝ ∞ (fun t => (w k t : ℂ)) := by
    have hPoint (t : ℝ) : w k t = d.symm (Complex.equivRealProdCLM.symm (θ t, h k)) := by
      apply d.injective
      rw [d.apply_symm_apply]
      exact hChartPoint (h k) (θ t)
    simp only [hPoint]
    exact (originalCuspSecantChart_contDiff_inverse P false).comp
      (Complex.equivRealProdCLM.symm.contDiff.comp (hθ.prodMk contDiff_const))
  have hθStep (t : ℝ) : θ (t+1) = θ t + shift := by
    change (d (w₀ (t+1))).re = _
    rw [hWDeck₀]
    change (d (g.val • w₀ t)).re = _
    rw [originalCuspSecantChart_deck_add P g.val false shift hGForm,
      Complex.add_re, Complex.ofReal_re]
  have hWDeck (k : ℕ) (t : ℝ) : w k (t+1) = g.val • w k t := by
    change P • logHeightPoint (h k) (θ (t+1)) = g.val • (P • logHeightPoint (h k) (θ t))
    apply d.injective
    rw [originalCuspSecantChart_deck_add P g.val false shift hGForm,
      hChartPoint, hChartPoint, hθStep]
    apply Complex.ext <;> simp
  have hRange (k : ℕ) : range (w k) ⊆ range (fun s : ℝ => P • ambientCuspUpper 0 (-(h k), s)) := by
    rintro _ ⟨t, rfl⟩
    exact ⟨θ t, (congrArg (P • ·) (hLogHeight (h k) (θ t))).symm⟩
  obtain ⟨tr, terminal, hDeckPoint, hInitial, hModel, hTerminal⟩ :=
    exists_actual_cusp_terminal_data_of_original_lifts g.val P shift hGForm
      q hq hDeck w hw hWDeck h (hHeight 0) hRange
  have hScale (t : ℝ) : cuspClassShift Γ c * (0 + 1 * (θ t / L)) = θ t := by
    change L * (0 + 1 * (θ t / L)) = θ t
    rw [one_mul, zero_add, mul_div_cancel₀ _ hL]
  have hAt (k : ℕ) (t : ℝ) : π (w k t) ∈ region k := by
    have he := hHere k 0 (θ t / L)
    dsimp only at he
    rw [hScale t] at he
    exact he
  have hStep (k : ℕ) (t : ℝ) : (push k).coverLift (1, w k t) = w (k + 1) t := by
    have he := hPush k 0 (θ t / L)
    dsimp only at he
    rw [hScale t] at he
    exact he
  have hLimit : (⋃ _ : Unit, ⋂ k, Subtype.val ⁻¹' region k : Set X) = ∅ := by
    rw [iUnion_const, ← preimage_iInter, hEmpty, preimage_empty]
  let S : Finset (Classes.Primitive Γ) := ∅
  have hWall : (⋃ c' ∈ S, finiteCutTrace Δ hf F hs hd z hz c') = (∅ : Set X) := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨c', hc', _⟩ := mem_iUnion₂.mp hx
    exact Finset.notMem_empty c' hc'
  have hLimitWall : (⋃ _ : Unit, ⋂ k, Subtype.val ⁻¹' region k : Set X) =
      (⋃ c' ∈ S, finiteCutTrace Δ hf F hs hd z hz c') ∪ (∅ : Set X) :=
    hLimit.trans ((union_empty _).trans hWall).symm
  rw [← hWall]
  refine ⟨finiteCut_terminalPlacement_of_selected_walls Δ hf F hs hd z hz D (fun _ : Fin 1 => f)
    S ∅ ∅ Set.finite_empty (empty_subset _) (by simp [S])
    (by simpa only [iUnion_const] using hFront) A (fun k (_ : Unit) => push k)
    (fun _ : Unit => region) (fun _ => ()) (fun _ => hClosed) (fun _ => hRegionAnti)
    (fun _ _ _ _ _ hne => False.elim (hne (Subsingleton.elim _ _))) (fun k _ => hFixed k)
    hLimitWall isClosed_empty
    (fun _ => tr) (fun _ => P) (fun _ => g) (fun _ => hDeckPoint) ?_
    (fun k _ => terminal k) (fun k _ => hModel k) ?_ ?_ ?_⟩
  · intro _ t
    rw [hInitial]
    exact hProj t
  · intro _ t
    rw [hInitial, hTerminal, hInitialW]
    exact (hMove₀ t.val).symm
  · intro k i t
    rw [hTerminal, hTerminal]
    exact hStep k t.val
  · intro k i t
    rw [hTerminal]
    exact hAt k t.val

include hz in
/-- For an original smooth simple peripheral contour, recover its actual
parabolic class, aligned original lift, and written orientation. -/
theorem exists_actual_original_cusp_lift_of_smooth_contour
    (f : ClosedLoop X) (hfSimple : f.Simple) (hfSmooth : smoothClosedLoop Γ C f)
    (hfInside : f.trace ⊆ relativeInterior Γ C)
    (hNonNull : basedClass (closedPieceLoopInOrbit f) ≠ 1)
    (hZero : ¬ (closedPieceLoopInOrbit f).PositiveHomotopyLength) :
    ∃ (c : ParabolicCuspClass Γ) (g : Γ) (p : ℝ → ℍ),
      (g = (cuspClassPrimitive Γ c).val ∨ g = (cuspClassPrimitive Γ c).val⁻¹) ∧
      ContDiff ℝ ∞ (fun t => (p t : ℂ)) ∧
      (∀ t, deriv (fun s => (p s : ℂ)) t ≠ 0) ∧
      InjOn (π ∘ p) (Ico (0 : ℝ) 1) ∧ (∀ t, p (t + 1) = g • p t) ∧
      (∀ t : unitInterval, π (p t.val) = (f.map t).val) ∧
      (∀ t, π (p t) ∈ interior (imageDomain Γ C)) ∧
      range (π ∘ p) = (closedPieceLoopInOrbit f).trace := by
  classical
  obtain ⟨q, η, hq, hReg, hProj, hDeck⟩ :=
    smoothClosedLoop_exists_smooth_regular_deck_lift Γ f hfSmooth
  let f₀ := closedPieceLoopInOrbit f
  have hf₀ : f₀.Simple := fun x hx y hy he => hfSimple hx hy (Subtype.ext he)
  let ℓ : C(unitInterval, ℍ) := ⟨fun t => q t.val,
    (UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hq.continuous).comp continuous_subtype_val⟩
  have hLift : π ∘ ℓ = f₀.map := funext hProj
  have hEnd : ℓ 1 = η.val • ℓ 0 := by
    change q 1 = η • q 0
    simpa only [zero_add] using hDeck 0
  have hNonidentity : η ≠ 1 := by
    intro he
    have hLoop : SubgroupLoops.projectedLoop Γ ℓ η hEnd = f₀ := by
      apply WP.Critical.ShortConfiguration.ClosedLoop.ext_map
      ext t
      exact congrFun hLift t
    apply hNonNull
    change basedClass f₀ = 1
    rw [← hLoop]
    apply (Loops.fundamentalGroupEquiv Γ (ℓ 0)).injective
    rw [basedClass_projectedLoop]
    calc
      MulOpposite.op η = MulOpposite.op (1 : Γ) := congrArg MulOpposite.op he
      _ = _ := (map_one (Loops.fundamentalGroupEquiv Γ (ℓ 0))).symm
  have hTrace : |Matrix.trace η.val.val| = 2 := by
    apply (abs_trace_ge_two Γ η).antisymm'
    apply le_of_not_gt
    intro hHyper
    exact hZero ((positiveHomotopyLength_iff_hyperbolic Γ f₀ ℓ hLift η hEnd).mpr hHyper)
  have hPrimitive : η ∈ primitiveParabolics Γ :=
    ⟨hNonidentity, hTrace, primitive_of_simple_parabolic_lift Γ f₀ hf₀ ℓ
      (congrFun hLift) η hEnd hNonidentity hTrace⟩
  let c : ParabolicCuspClass Γ := Quotient.mk (parabolicCuspSetoid Γ) ⟨η, hPrimitive⟩
  let a := cuspClassPrimitive Γ c
  have hClasses : (Quotient.mk (parabolicCuspSetoid Γ) a : ParabolicCuspClass Γ) =
      Quotient.mk (parabolicCuspSetoid Γ) ⟨η, hPrimitive⟩ := Quotient.out_eq c
  obtain ⟨b, hη⟩ := (parabolicCuspClass_eq_iff Γ a ⟨η, hPrimitive⟩).mp hClasses
  obtain ⟨g, hg, hConj⟩ : ∃ g : Γ, (g = a.val ∨ g = a.val⁻¹) ∧ η = b * g * b⁻¹ := by
    rcases hη with hη | hη
    · exact ⟨a.val, Or.inl rfl, hη⟩
    · exact ⟨a.val⁻¹, Or.inr rfl, hη⟩
  let p (t : ℝ) := b⁻¹ • q t
  obtain ⟨hp, hpRegular⟩ := contDiff_regular_actual_mobius_lift ((b⁻¹ : Γ) : SL(2, ℝ)) q hq hReg
  have hpDeck (t : ℝ) : p (t + 1) = g • p t := by
    change b⁻¹ • q (t + 1) = g • (b⁻¹ • q t)
    rw [hDeck, hConj, mul_smul, mul_smul, inv_smul_smul]
  have hpProjected (t : ℝ) : π (p t) = π (q t) :=
    OrbitSurface.projection_smul Γ b⁻¹ (q t)
  have hpProj (t : unitInterval) : π (p t.val) = (f.map t).val :=
    (hpProjected t.val).trans (hProj t)
  have hpSimple : InjOn (π ∘ p) (Ico (0 : ℝ) 1) := by
    intro x hx y hy he
    let x' : unitInterval := ⟨x, ⟨hx.1, hx.2.le⟩⟩
    let y' : unitInterval := ⟨y, ⟨hy.1, hy.2.le⟩⟩
    have hEq : f.map x' = f.map y' :=
      Subtype.ext ((hpProj x').symm.trans (he.trans (hpProj y')))
    exact congrArg Subtype.val
      (hfSimple (show x' ∈ Ico 0 1 from hx) (show y' ∈ Ico 0 1 from hy) hEq)
  have hpTrace : range (π ∘ p) = f₀.trace :=
    original_lift_projected_trace_eq f₀ p hpProj g hpDeck
  have hpInside (t : ℝ) : π (p t) ∈ interior (imageDomain Γ C) := by
    obtain ⟨s, hs⟩ := (hpTrace ▸ mem_range_self t : π (p t) ∈ f₀.trace)
    have hi := hfInside (mem_range_self s)
    rw [finiteCut_relativeInterior_eq Δ F z hz] at hi
    rw [← hs, ← componentOrbitImage_eq_domain_interior Δ F z hz]
    exact hi
  exact ⟨c,g,p,hg,hp,hpRegular,hpSimple,hpDeck,hpProj,hpInside,hpTrace⟩

include hf hs hd hz in
/-- For a simple smooth non-null contour with zero homotopy length in
the original cut interior, its actual lift selects the original cusp and
constructs the full terminal-placement interface. -/
theorem finiteCut_terminalPlacement_of_single_smooth_cusp_contour
    (D : Set X) (f : ClosedLoop X) (hFront : frontier D = f.trace)
    (hfSimple : f.Simple) (hfSmooth : smoothClosedLoop Γ C f)
    (hfInside : f.trace ⊆ relativeInterior Γ C)
    (hNonNull : basedClass (closedPieceLoopInOrbit f) ≠ 1)
    (hZero : ¬ (closedPieceLoopInOrbit f).PositiveHomotopyLength) :
    Nonempty (CutTerminalPlacement D (fun _ : Fin 1 => f) ∅) := by
  obtain ⟨c,g,p,hg,hp,hpRegular,hpSimple,hpDeck,hpProj,hpInside,_⟩ :=
    exists_actual_original_cusp_lift_of_smooth_contour Δ F z hz f
      hfSimple hfSmooth hfInside hNonNull hZero
  exact finiteCut_terminalPlacement_of_single_cusp_contour_with_original_lift
    Δ hf F hs hd z hz D f hFront c g hg p hp hpRegular hpSimple hpDeck hpProj hpInside

end WP.Spectral.RelativeGeodesic
