import Papers.WP.Proof.Spectral.RawLowSpace.ConstantSpan
import Papers.WP.Proof.Spectral.ActualSmoothL2.Conjugation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.RawLowSpace
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.CriticalMatching
open WP.V5.Spectral.ActualLowFamily WP.V5.Spectral.ActualConjugation
open WP.V5.Spectral.ActualSmoothL2 WP.V5.Spectral.OriginalRayleigh
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
variable (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

omit [IsFiniteMeasure (ActualPDE.surfaceArea Γ)] in
/-- The approved FULL carrier dictionary yields actual smooth raw
representatives, rather than an assumed surjectivity field. -/
lemma eigenspace_le_source_range (lam:ℝ) :
    PartialSpectral.eigenspace (ActualOperator.laplacian Γ hG) lam≤LinearMap.range (toActualL2 Γ) := by
  intro u hu
  have he:u∈ActualPDE.eigenL2Vectors Γ lam:=by
    rw [←ActualOperator.eigenspace_carrier_eq_pde Γ hG lam]
    exact hu
  obtain ⟨f,hf,hfu⟩:=he
  exact ⟨⟨f,hf.1⟩,hfu⟩

lemma windowPlusConstant_le_source_range (t:ℝ) :
    windowPlusConstant Γ hG t≤LinearMap.range (toActualL2 Γ) := by
  apply sup_le
  · apply iSup_le
    intro e
    exact eigenspace_le_source_range Γ hG e.val.val
  · apply Submodule.span_le.mpr
    intro v hv
    rcases Set.mem_singleton_iff.mp hv with rfl
    exact ⟨⟨(fun _=>1),(source_constant_one_pde Γ).1⟩,rfl⟩

/-- A submodule of the ORIGINAL pointwise functions, not arbitrary
L2 representative selections. All old source smoothness is retained. -/
def rawWindow (t:ℝ) : Submodule ℂ (ActualPDE.Surface Γ→ℂ) :=
  ((windowPlusConstant Γ hG t).comap (toActualL2 Γ)).map (sourceSpace Γ).subtype

lemma mem_rawWindow (t:ℝ) (f:ActualPDE.Surface Γ→ℂ) :
    f∈rawWindow Γ hG t ↔ ∃hf:ActualPDE.IsSmoothSquareIntegrable Γ f,
      hf.2.toLp f∈windowPlusConstant Γ hG t := by
  constructor
  · rintro ⟨g,hg,hgf⟩
    change g.val=f at hgf
    subst f
    exact ⟨g.property,hg⟩
  · rintro ⟨hf,hmem⟩
    exact ⟨⟨f,hf⟩,hmem,rfl⟩

lemma rawWindow_smooth (t:ℝ) (f:rawWindow Γ hG t) :
    ActualPDE.IsSmoothSquareIntegrable Γ f.val :=
  ((mem_rawWindow Γ hG t f.val).mp f.property).choose

/-- The actual map from original raw functions onto the SAME complete
positive window plus literal constant. -/
def rawToWindow (t:ℝ) : rawWindow Γ hG t→ₗ[ℂ]windowPlusConstant Γ hG t where
  toFun f:=⟨(rawWindow_smooth Γ hG t f).2.toLp f.val,
    ((mem_rawWindow Γ hG t f.val).mp f.property).choose_spec⟩
  map_add' f g:=Subtype.ext (MemLp.toLp_add
    (rawWindow_smooth Γ hG t f).2 (rawWindow_smooth Γ hG t g).2)
  map_smul' c f:=Subtype.ext (MemLp.toLp_const_smul c (rawWindow_smooth Γ hG t f).2)

lemma rawToWindow_bijective (t:ℝ) : Function.Bijective (rawToWindow Γ hG t) := by
  constructor
  · intro f g hfg
    apply Subtype.ext
    exact original_smooth_eq_of_ae Γ f.val g.val (rawWindow_smooth Γ hG t f)
      (rawWindow_smooth Γ hG t g)
      ((MemLp.toLp_eq_toLp_iff (rawWindow_smooth Γ hG t f).2 (rawWindow_smooth Γ hG t g).2).mp (congrArg Subtype.val hfg))
  · intro u
    obtain ⟨f,hf⟩:=windowPlusConstant_le_source_range Γ hG t u.property
    have hmem:f.val∈rawWindow Γ hG t:=
      (mem_rawWindow Γ hG t f.val).mpr ⟨f.property,by change toActualL2 Γ f∈windowPlusConstant Γ hG t;rw [hf];exact u.property⟩
    exact ⟨⟨f.val,hmem⟩,Subtype.ext hf⟩

def rawWindowEquiv (t:ℝ) : rawWindow Γ hG t≃ₗ[ℂ]windowPlusConstant Γ hG t :=
  LinearEquiv.ofBijective (rawToWindow Γ hG t) (rawToWindow_bijective Γ hG t)

instance rawWindow_finite (t:ℝ) : FiniteDimensional ℂ (rawWindow Γ hG t) :=
  FiniteDimensional.of_injective (rawToWindow Γ hG t) (rawToWindow_bijective Γ hG t).1

/-- Exact original count PLUS ONE at the raw pointwise level. -/
theorem rawWindow_finrank (t:ℝ) :
    Module.finrank ℂ (rawWindow Γ hG t)=Module.finrank ℂ (actualWindowSpace Γ hG t)+1 :=
  (rawWindowEquiv Γ hG t).finrank_eq.trans (windowPlusConstant_finrank Γ hG t)

/-- This is real pointwise conjugation stability, proved using the actual
operator and actual full-support uniqueness; not an extra source field. -/
theorem rawWindow_conjugate (t:ℝ) (f:rawWindow Γ hG t) :
    (fun p=>star (f.val p))∈rawWindow Γ hG t := by
  apply (mem_rawWindow Γ hG t _).mpr
  refine ⟨smoothSquareIntegrable_conjugate Γ f.val (rawWindow_smooth Γ hG t f),?_⟩
  rw [←actualConjugate_toLp Γ f.val (rawWindow_smooth Γ hG t f).2]
  exact windowPlusConstant_conjugate Γ hG t _ (rawToWindow Γ hG t f).property
end WP.V5.Spectral.RawLowSpace
