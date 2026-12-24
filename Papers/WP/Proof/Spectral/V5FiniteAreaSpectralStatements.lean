import Papers.WP.Proof.Spectral.ActualLaplacian.GlobalEnergy.ZeroEigenspace
import Papers.WP.Proof.Spectral.ActualCuspSubquarter.FiniteSubquarter
import Papers.WP.Proof.Spectral.ActualLaplacian.FiniteEigenspaces.FiniteDimension
import Papers.WP.Proof.Spectral.ActualCuspSpectrumExclusion
import Papers.WP.Proof.Spectral.ActualCuspWeylSpectrum
import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges
import Papers.WP.Proof.Spectral.CriticalMatching.FiniteEigenspaceDimension
import Papers.WP.Proof.Spectral.OriginalRayleigh.Constant
import Papers.WP.Proof.Spectral.ZeroModes.ClosedSymmetry
import Papers.WP.Proof.Spectral.ZeroModes.SmoothZeroEnergy
import Papers.WP.Proof.Spectral.CriticalMatching.Complement.KernelComplementResolvent
import Papers.WP.Proof.Spectral.Classical.IsolatedSpectralPoint

/-! Classical finite-area, noncompact spectral statements for the SAME actual
quotient and closed PDE operator. These are temporary Task2 statements only.

Precise independent source locators:
* Monk--Naud, Spectral Gaps on Large Hyperbolic Surfaces, ICM 2026,
  Section 1.1.1 (Definition), DOI 10.1137/25M1805527: zero constants,
  finitely many finite-multiplicity subquarter eigenvalues, and the one-quarter
  continuous threshold in the finite-area case.
* Borthwick, Spectral Theory on Hyperbolic Surfaces, July 2010 Dartmouth
  lecture slides, physical pages 31, 33--38 and 41: noncompact absolutely
  continuous spectrum, cusp restriction, embedded cusp eigenvalues, residual
  eigenspaces, the orthogonal decomposition and the multiple-cusp version.
  Only these downloaded slides are used as read source evidence here.

The quotient has no boundary and is complete by the public ProperSpace instance.
Finite area is an actual measure hypothesis; noncompactness distinguishes at
least one cusp from closed surfaces. No WP law or genus-to-Gamma bridge is assumed.
-/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving.ActualOperator
open Set MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups ENNReal Topology
open PartialSpectral

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

/-- Includes the zero eigenspace, whose actual dimension is one on this connected
finite-area quotient. The constant is not part of lowSpectrum. -/
theorem zero_eigenspace_eq_constants
    (hC : GraphSingleValued (closedDifferentialGraph Γ)) :
    PartialSpectral.eigenspace (laplacian Γ hC) 0 = constants Γ := by
  exact zero_eigenspace_eq_constants_from_graph_energy Γ hC

/-- All L2 eigenvalue multiplicities, including embedded cusp eigenvalues, are
finite; this conclusion does not mean every eigenvalue is isolated in full spectrum. -/
theorem finite_area_eigenspaces
    (hC : GraphSingleValued (closedDifferentialGraph Γ)) (lam : ℝ) :
    FiniteDimensional ℂ (PartialSpectral.eigenspace (laplacian Γ hC) lam) :=
  finite_dimensional_actual_eigenspace Γ hC lam

/-- This finite positive subquarter set includes both cuspidal and residual modes. -/
theorem finite_area_subquarter_finite
    (hC : GraphSingleValued (closedDifferentialGraph Γ)) :
    Set.Finite {lam : ℝ | 0 < lam ∧ lam < 1 / 4 ∧
      PartialSpectral.IsEigenvalue (laplacian Γ hC) lam} :=
  finite_actual_positive_subquarter_eigenvalues Γ hC

/-- The actual full low-spectrum measure has finite total mass. This theorem,
not a measure-carrier field, supplies local finiteness/counting admissibility. -/
theorem finite_area_lowSpectrum_finite
    (hC : GraphSingleValued (closedDifferentialGraph Γ)) :
    IsFiniteMeasure (lowSpectrum Γ hC) := by
  classical
  let A := laplacian Γ hC
  let S := {lam : ℝ | 0 < lam ∧ lam < 1 / 4 ∧ IsEigenvalue A lam}
  let mass (lam : ℝ) : ℝ≥0∞ :=
    (if 0 < lam ∧ lam < 1 / 4 then multiplicity A lam • Measure.dirac lam else 0) univ
  have hS : S.Finite := finite_area_subquarter_finite Γ hC
  have hOutside (lam : ℝ) (hlam : lam ∉ hS.toFinset) : mass lam = 0 := by
    by_cases h : 0 < lam ∧ lam < 1 / 4
    · have hBot : eigenspace A lam = ⊥ := by
        by_contra hNonzero
        exact hlam (hS.mem_toFinset.mpr ⟨h.1,h.2,hNonzero⟩)
      dsimp only [mass]
      rw [ite_eq_left h, PartialSpectral.multiplicity, hBot,
        WP.V5.Spectral.FunnelSmallSpectrumProof.extendedDimension_bot, zero_smul]
      simp
    · dsimp only [mass]
      rw [ite_eq_right h]
      simp
  have hFinite (lam : ℝ) (hlam : lam ∈ hS.toFinset) : mass lam < ⊤ := by
    obtain ⟨hpos,hquarter,_⟩ := hS.mem_toFinset.mp hlam
    let _ : FiniteDimensional ℂ (eigenspace A lam) := finite_area_eigenspaces Γ hC lam
    dsimp only [mass]
    rw [ite_eq_left ⟨hpos,hquarter⟩, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ lam), mul_one, PartialSpectral.multiplicity,
      WP.V5.Stage1.CriticalMatching.extendedDimension_eq_finrank]
    exact ENNReal.natCast_lt_top _
  constructor
  change (Measure.sum fun lam : ℝ =>
    if 0 < lam ∧ lam < 1 / 4 then multiplicity A lam • Measure.dirac lam else 0) univ < ⊤
  rw [Measure.sum_apply _ MeasurableSet.univ]
  change (∑' lam, mass lam) < ⊤
  rw [tsum_eq_sum hOutside]
  exact ENNReal.sum_lt_top.mpr hFinite

/-- The constants-perp part is a self-adjoint reducing restriction on the same
Hilbert space; no spectral gap conclusion is part of its definition. -/
theorem meanZero_part_selfAdjoint
    (hC : GraphSingleValued (closedDifferentialGraph Γ)) :
    IsSelfAdjoint (PartialSpectral.part (laplacian Γ hC) (meanZero Γ)) := by
  let A := laplacian Γ hC
  let K := constants Γ
  let V := meanZero Γ
  let B := PartialSpectral.part A V
  let _ : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (finite_singleton _)
  have hA : IsSelfAdjoint A := laplacian_selfAdjoint Γ hC
  have hAdj : A.adjoint = A := LinearPMap.isSelfAdjoint_def.mp hA
  have hSymm : A.IsFormalAdjoint A := by
    have h := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
    rwa [hAdj] at h
  have hKernel (k : K) : ∃ hk : (k : H Γ) ∈ A.domain, A ⟨k.val,hk⟩ = 0 := by
    have hk : k.val ∈ eigenspace A 0 := by
      rw [zero_eigenspace_eq_constants Γ hC]
      exact k.property
    obtain ⟨hk,hZero⟩ :=
      (WP.V5.Spectral.FunnelSmallSpectrumProof.mem_eigenspace_iff A 0 k.val).mp hk
    exact ⟨hk,by simpa only [Complex.ofReal_zero,zero_smul] using hZero⟩
  have hRange (u : A.domain) : A u ∈ V := by
    apply (K.mem_orthogonal _).mpr
    intro k hk
    obtain ⟨hd,hZero⟩ := hKernel ⟨k,hk⟩
    have hs := hSymm ⟨k,hd⟩ u
    rw [hZero,inner_zero_left] at hs
    exact hs.symm
  let P := V.orthogonalProjectionOnto
  have hGraph {x y : V} : (x,y) ∈ B.graph ↔ ((x : H Γ),(y : H Γ)) ∈ A.graph := by
    change (x,y) ∈ (operatorFromGraph (partGraph A V) _).graph ↔ _
    rw [operatorFromGraph_graph]
    rfl
  let projK (u : A.domain) : K := K.orthogonalProjectionOnto u.val
  let reduced (u : A.domain) : A.domain := u - ⟨(projK u).val,(hKernel (projK u)).choose⟩
  have hReduced (u : A.domain) : (reduced u : H Γ) = (P u.val : H Γ) :=
    (K.starProjection_orthogonal_val u.val).symm
  have hValue (u : A.domain) : A (reduced u) = A u := by
    change A.toFun (u - ⟨(projK u).val,(hKernel (projK u)).choose⟩) = A u
    rw [map_sub]
    change A u - A ⟨(projK u).val,(hKernel (projK u)).choose⟩ = A u
    rw [(hKernel (projK u)).choose_spec,sub_zero]
  have hProjected (u : A.domain) : (P u.val,⟨A u,hRange u⟩) ∈ B.graph := by
    apply hGraph.mpr
    change ((P u.val : H Γ), A u) ∈ A.graph
    rw [← hReduced u, ← hValue u]
    exact A.mem_graph (reduced u)
  have hDense : Dense (B.domain : Set V) := by
    have hProjRange : DenseRange P :=
      (show Function.Surjective P from fun v => ⟨v.val,V.orthogonalProjectionOnto_mem_subspace_eq_self v⟩).denseRange
    apply (hProjRange.dense_image P.continuous hA.dense_domain).mono
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨v,hv,_⟩ := (B.mem_graph_iff).mp (hProjected ⟨u,hu⟩)
    change (v : V) = P u at hv
    rw [← hv]
    exact v.property
  change IsSelfAdjoint B
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hDense]
  ext p
  obtain ⟨x,y⟩ := p
  calc
    (x,y) ∈ B.graph.adjoint ↔ ((x : H Γ),(y : H Γ)) ∈ A.graph.adjoint := by
      rw [Submodule.mem_adjoint_iff,Submodule.mem_adjoint_iff]
      constructor
      · intro h a b hab
        obtain ⟨u,hu,huv⟩ := A.mem_graph_iff.mp hab
        change u.val = a at hu
        change A u = b at huv
        subst a b
        have hTest := h (P u.val) ⟨A u,hRange u⟩ (hProjected u)
        change inner ℂ (A u) x.val - inner ℂ (P u.val : H Γ) y.val = 0 at hTest
        rw [← hReduced] at hTest
        change inner ℂ (A u) x.val - inner ℂ (u.val - K.starProjection u.val) y.val = 0 at hTest
        have hOrth :=
          (K.mem_orthogonal y.val).mp y.property _ (K.starProjection_apply_mem u.val)
        rwa [inner_sub_left,hOrth,sub_zero] at hTest
      · intro h a b hab
        exact h a.val b.val (hGraph.mp hab)
    _ ↔ ((x : H Γ),(y : H Γ)) ∈ A.graph := by
      rw [← LinearPMap.adjoint_graph_eq_graph_adjoint hA.dense_domain,hAdj]
    _ ↔ (x,y) ∈ B.graph := hGraph.symm

/-- Noncompactness is essential here: on a closed surface the essential spectrum
is empty and the spectral gap is not defined to be capped at one quarter. -/
theorem finite_area_noncompact_spectrum
    (hC : GraphSingleValued (closedDifferentialGraph Γ))
    (hnoncompact : ¬ IsCompact (Set.univ : Set (ActualPDE.Surface Γ))) :
    PartialSpectral.realSpectrum (laplacian Γ hC) ⊆ Ici 0 ∧
    PartialSpectral.essentialRealSpectrum (laplacian Γ hC) = Ici (1 / 4 : ℝ) ∧
    (∀ lam : ℝ, lam < 1 / 4 →
      (lam ∈ PartialSpectral.realSpectrum (laplacian Γ hC) ↔
        PartialSpectral.IsEigenvalue (laplacian Γ hC) lam)) := by
  let A := laplacian Γ hC
  have hEssential : PartialSpectral.essentialRealSpectrum A = Ici (1 / 4 : ℝ) :=
    Subset.antisymm (actual_essentialRealSpectrum_subset_quarter_ray Γ hC)
      (quarter_ray_subset_actual_essentialRealSpectrum Γ hC hnoncompact)
  exact ⟨WP.V5.Spectral.OperatorFormCore.nonnegative_selfAdjoint_realSpectrum_subset A
      (laplacian_selfAdjoint Γ hC) (laplacian_isClosed Γ hC) (laplacian_nonnegative Γ hC),
    hEssential, fun lam hlt =>
      PartialSpectral.mem_realSpectrum_iff_isEigenvalue_below_essential A hEssential hlt⟩

/-- This is the independent finite-area identification needed for the paper's
one-quarter convention. The left side uses the true resolvent spectrum. -/
theorem finite_area_noncompact_gap
    (hC : GraphSingleValued (closedDifferentialGraph Γ))
    (hnoncompact : ¬ IsCompact (Set.univ : Set (ActualPDE.Surface Γ))) :
    spectralGap Γ hC = ActualPDE.cappedPdeGap Γ ∧
    0 < spectralGap Γ hC ∧ spectralGap Γ hC ≤ 1 / 4 ∧
    ((∀ lam : ℝ, 0 < lam → lam < 1 / 4 →
      ¬ PartialSpectral.IsEigenvalue (laplacian Γ hC) lam) →
      spectralGap Γ hC = 1 / 4) := by
  open WP.V5.Stage1.CriticalComplement WP.V5.Spectral.FunnelSmallSpectrumProof in
  let A := laplacian Γ hC
  let K := constants Γ
  let V := meanZero Γ
  let B := part A V
  let _ : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (finite_singleton _)
  have hK (k : K) : ∃ hk : (k : H Γ) ∈ A.domain, A ⟨k,hk⟩ = 0 := by
    have hm : (k : H Γ) ∈ eigenspace A 0 := (zero_eigenspace_eq_constants Γ hC) ▸ k.property
    obtain ⟨hd,he⟩ := (mem_eigenspace_iff A 0 k).mp hm
    exact ⟨hd,by simpa only [Complex.ofReal_zero,zero_smul] using he⟩
  have hV (x : A.domain) : A x ∈ V := by
    refine (K.mem_orthogonal _).mpr ?_
    intro k hk
    obtain ⟨hd,hz⟩ := hK ⟨k,hk⟩
    have he := laplacian_formal_adjoint_of_compact_core Γ hC ⟨k,hd⟩ x
    rw [hz,inner_zero_left] at he
    exact he.symm
  let kpart (x : A.domain) : A.domain := by
    let k := K.orthogonalProjectionOnto (x : H Γ)
    exact ⟨k,(hK k).choose⟩
  have hkpart (x : A.domain) : A (kpart x) = 0 :=
    (hK (K.orthogonalProjectionOnto (x : H Γ))).choose_spec
  have hPV (x : A.domain) : V.starProjection x = ((x - kpart x : A.domain) : H Γ) :=
    K.starProjection_orthogonal_val x.val
  have hdV (x : A.domain) : V.starProjection x ∈ A.domain :=
    hPV x ▸ (x - kpart x).property
  have hComm (x : A.domain) : A ⟨V.starProjection x,hdV x⟩ = V.starProjection (A x) := by
    rw [V.starProjection_eq_self_iff.mpr (hV x)]
    rw [show (⟨V.starProjection x,hdV x⟩ : A.domain) = x - kpart x from Subtype.ext (hPV x)]
    change A.toFun (x - kpart x) = A.toFun x
    rw [map_sub]
    change A x - A (kpart x) = A x
    rw [hkpart,sub_zero]
  have hSubset : realSpectrum B ⊆ realSpectrum A := reducing_realSpectrum_subset A V hdV hComm
  have hLift (lam : ℝ) (hN : lam ≠ 0) (hlam : lam ∈ realSpectrum A) : lam ∈ realSpectrum B := by
    intro hn
    exact hlam (kernel_complement_resolvent_extend A K hK hV (Complex.ofReal_ne_zero.mpr hN) hn)
  obtain ⟨hNonneg,hEss,hEigen⟩ := finite_area_noncompact_spectrum Γ hC hnoncompact
  have hQuarterA : (1 / 4 : ℝ) ∈ realSpectrum A := by
    have hq : (1 / 4 : ℝ) ∈ essentialRealSpectrum A := by rw [hEss]; exact (le_rfl : (1 / 4 : ℝ) ≤ 1 / 4)
    exact hq.1
  have hQuarter := hLift (1 / 4) (by norm_num) hQuarterA
  have hNonnegB : realSpectrum B ⊆ Ici 0 := hSubset.trans hNonneg
  have hIsolated (hz : (0 : ℝ) ∈ realSpectrum A) : ∃ ε : ℝ, 0 < ε ∧
      realSpectrum A ∩ Ioo (-ε) ε = {0} := by
    have hNotEss : (0 : ℝ) ∉ essentialRealSpectrum A := by rw [hEss]; norm_num
    have hIso : IsIsolatedFiniteMultiplicityEigenvalue A 0 := by
      by_contra h
      exact hNotEss ⟨hz,h⟩
    obtain ⟨_,_,ε,hε,hEq⟩ := hIso
    exact ⟨ε,hε,by simpa only [zero_sub,zero_add] using hEq⟩
  have hZero : (0 : ℝ) ∉ realSpectrum B := by
    intro hz
    obtain ⟨ε,hε,hEq⟩ := hIsolated (hSubset hz)
    have hIsoB : realSpectrum B ∩ Ioo (0 - ε) (0 + ε) = {0} := by
      simp only [zero_sub,zero_add]
      refine Subset.antisymm ?_ ?_
      · intro x hx
        exact hEq.le ⟨hSubset hx.1,hx.2⟩
      · intro x hx
        have hxz := mem_singleton_iff.mp hx
        subst x
        exact ⟨hz,⟨neg_lt_zero.mpr hε,hε⟩⟩
    let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
    let : TopologicalSpace.SeparableSpace V := by infer_instance
    have hEigenB := WP.V5.Spectral.IsolatedSpectralPointClassical.isolated_spectral_point_eigenvalue
      V B (meanZero_part_selfAdjoint Γ hC) 0 hz ⟨ε,hε,hIsoB⟩
    apply hEigenB
    apply bot_unique
    intro u hu
    obtain ⟨hd,hEig⟩ := (mem_eigenspace_iff B 0 u).mp hu
    have hCoe := part_apply_coe A V ⟨u,hd⟩
    have hAu : (u : H Γ) ∈ eigenspace A 0 := by
      refine (mem_eigenspace_iff A 0 u).mpr ⟨part_domain_mem_ambient A V ⟨u,hd⟩,?_⟩
      rw [←hCoe,hEig]
      rfl
    have huK : (u : H Γ) ∈ K := by
      change (u : H Γ) ∈ eigenspace (laplacian Γ hC) 0 at hAu
      rwa [zero_eigenspace_eq_constants Γ hC] at hAu
    have hzu := inner_self_eq_zero.mp ((K.mem_orthogonal _).mp u.property _ huK)
    exact (Submodule.mem_bot ℂ).mpr (Subtype.ext hzu)
  have hPositive (x : ℝ) (hx : x ∈ realSpectrum B) : 0 < x :=
    lt_of_le_of_ne (hNonnegB hx) (fun h => hZero (h ▸ hx))
  let S := {(1 / 4 : ℝ)} ∪ {lam : ℝ | 0 < lam ∧ lam < 1 / 4 ∧ ActualPDE.IsL2PdeEigenvalue Γ lam}
  have hPde (x : ℝ) : ActualPDE.IsL2PdeEigenvalue Γ x ↔ IsEigenvalue A x := by
    change (∃ v : H Γ, v ∈ ActualPDE.eigenL2Vectors Γ x ∧ v ≠ 0) ↔ eigenspace A x ≠ ⊥
    rw [← eigenspace_carrier_eq_pde Γ hC x]
    constructor
    · rintro ⟨v,hv,hne⟩ hb
      exact hne ((Submodule.mem_bot ℂ).mp (hb ▸ hv))
    · exact Submodule.exists_mem_ne_zero_of_ne_bot
  have hSSubset : S ⊆ realSpectrum B := by
    intro x hx
    rcases hx with hx|hx
    · obtain rfl := mem_singleton_iff.mp hx
      exact hQuarter
    · exact hLift x hx.1.ne' ((hEigen x hx.2.1).mpr ((hPde x).mp hx.2.2))
  have hLow (x : ℝ) (hx : x ∈ realSpectrum B) (h : x < 1 / 4) : x ∈ S :=
    Or.inr ⟨hPositive x hx,h,(hPde x).mpr ((hEigen x h).mp (hSubset hx))⟩
  have hBoard : (1 / 4 : ℝ) ∈ S := Or.inl rfl
  have hBdd : BddBelow (realSpectrum B) := ⟨0,fun _ hx => (hPositive _ hx).le⟩
  have hQBound := csInf_le hBdd hQuarter
  change sInf (realSpectrum B) = sInf S ∧ 0 < sInf (realSpectrum B) ∧
    sInf (realSpectrum B) ≤ 1 / 4 ∧ _
  refine ⟨le_antisymm ?_ ?_,?_ ,hQBound,?_⟩
  · exact le_csInf ⟨_,hBoard⟩ (fun x hx => csInf_le hBdd (hSSubset hx))
  · apply le_csInf ⟨_,hQuarter⟩
    intro x hx
    by_cases h : x < 1 / 4
    · exact csInf_le (hBdd.mono hSSubset) (hLow x hx h)
    · exact (csInf_le (hBdd.mono hSSubset) hBoard).trans (le_of_not_gt h)
  · have hZeroA : (0 : ℝ) ∈ realSpectrum A := (hEigen 0 (by norm_num)).mpr (by
      intro hBot
      have hIn := WP.V5.Spectral.OriginalRayleigh.source_oneL2_mem_eigenspace_zero Γ hC
      exact WP.V5.Spectral.OriginalRayleigh.source_oneL2_ne_zero Γ
        ((Submodule.mem_bot ℂ).mp (hBot ▸ hIn)))
    obtain ⟨ε,hε,hEq⟩ := hIsolated hZeroA
    have hle : ε ≤ sInf (realSpectrum B) := by
      apply le_csInf ⟨_,hQuarter⟩
      intro x hx
      by_contra h
      have hx' : x ∈ realSpectrum A ∩ Ioo (-ε) ε :=
        ⟨hSubset hx,⟨(neg_lt_zero.mpr hε).trans (hPositive x hx),lt_of_not_ge h⟩⟩
      exact (hPositive x hx).ne' (mem_singleton_iff.mp (hEq.le hx'))
    exact hε.trans_le hle
  · intro h
    refine le_antisymm hQBound (le_csInf ⟨_,hQuarter⟩ ?_)
    intro x hx
    by_contra hxq
    exact h x (hPositive x hx) (lt_of_not_ge hxq)
      ((hEigen x (lt_of_not_ge hxq)).mp (hSubset hx))

end WP.V5.Task2.CriticalMoving.ActualOperator
