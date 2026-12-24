import Papers.WP.Proof.Geometry.ActualStockWeakSimilarity.Energy

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.StockWeakSimilarity
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.CuspPointH1 WP.V5.Spectral.FilledFunction
open WP.V5.Spectral.CuspEuclideanArea WP.V5.Spectral.CuspPhysicalArea WP.V5.Spectral.SourceCuspFilling
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Task2.CriticalMoving Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups _root_.Topology ENNReal
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- ORIGINAL unnormalized stock chart domain, with its original radius.
The product-plane max norm never substitutes for the actual complex disk. -/
def actualStockDomain : Set Plane := {p|‖Complex.measurableEquivRealProd.symm p‖<fillRadius}

/-- Genuine actual H1 on the WHOLE ORIGINAL, UNNORMALIZED stock chart.
Both derivatives are the actual Frechet derivatives of the same original
function. The inverse similarity is constructed, and its full area and
cotangent factors cancel to the exact ORIGINAL physical cusp energy. -/
theorem actual_stock_chart_h1 (j:Fin C.atlas.count) (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet)
    (hL2:MemLp f 2 (OrbitSurface.area C.lift.group))
    (hE:(∫⁻x,ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf x)
      ∂OrbitSurface.area C.lift.group)<⊤) :
    let F:Plane→ℂ := fun p=>stockFunction C (sourceCuspEquiv C j) f (Complex.measurableEquivRealProd.symm p)
    MemLp F 2 (volume.restrict actualStockDomain) ∧
    MemLp (fun p=>fderiv ℝ F p (1,0)) 2 (volume.restrict actualStockDomain) ∧
    MemLp (fun p=>fderiv ℝ F p (0,1)) 2 (volume.restrict actualStockDomain) ∧
    WeakGradientOn actualStockDomain F (fun p=>fderiv ℝ F p (1,0)) (fun p=>fderiv ℝ F p (0,1)) ∧
    (∫⁻p in actualStockDomain,ENNReal.ofReal (‖fderiv ℝ F p (1,0)‖^2+‖fderiv ℝ F p (0,1)‖^2)) =
      ∫⁻x in cuspRegion C.lift.group fillCut (C.atlas.generator j),
        ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf x) ∂OrbitSurface.area C.lift.group := by
  obtain ⟨c,hc,hfamily⟩ := actual_normalized_stock_h1 C j
  have h := hfamily f hf hL2 hE
  let a:ℂ := (fillRadius:ℂ)*c
  have hR : 0<fillRadius := WP.V5.Local.ConformalWitness.CuspPuncturedDisk.cuspDiskRadius_pos fillCut
  have ha:a≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (norm_ne_zero_iff.mp (hc ▸ one_ne_zero))
  have hnorm : ‖a‖=fillRadius := by simp only [a,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le,hc,mul_one]
  have hdom : stockDomain a=actualStockDomain := by unfold stockDomain actualStockDomain;rw [hnorm]
  let U:Plane→ℂ := fun p=>stockFunction C (sourceCuspEquiv C j) f
    ((fillRadius:ℂ)*Complex.measurableEquivRealProd.symm p*c)
  let F:Plane→ℂ := fun p=>stockFunction C (sourceCuspEquiv C j) f (Complex.measurableEquivRealProd.symm p)
  let dx:Plane→ℂ := fun p=>fderiv ℝ U p (1,0)
  let dy:Plane→ℂ := fun p=>fderiv ℝ U p (0,1)
  have hUF : U ∘ (similarity a ha).symm=F := by
    funext p
    change stockFunction C (sourceCuspEquiv C j) f
      ((fillRadius:ℂ)*Complex.measurableEquivRealProd.symm ((similarity a ha).symm p)*c)=_
    have he := similarity_complex a ha ((similarity a ha).symm p)
    rw [ContinuousLinearEquiv.apply_symm_apply] at he
    congr 1
    calc
      _ = a*Complex.measurableEquivRealProd.symm ((similarity a ha).symm p) := by dsimp [a];ring
      _ = _ := he.symm
  have hX : (fun p=>fderiv ℝ F p (1,0))=transportX a ha dx dy := by
    funext p
    rw [←hUF]
    exact (transported_actual_derivatives a ha U p).1
  have hY : (fun p=>fderiv ℝ F p (0,1))=transportY a ha dx dy := by
    funext p
    rw [←hUF]
    exact (transported_actual_derivatives a ha U p).2
  have hH := actual_similarity_h1 a ha U dx dy h.1 h.2.1 h.2.2.1 h.2.2.2.1
  rw [hdom,hUF,←hX,←hY] at hH
  refine ⟨hH.1,hH.2.1,hH.2.2.1,hH.2.2.2,?_⟩
  have henergy := actual_similarity_dirichlet_energy a ha dx dy
  rw [hdom,←hX,←hY] at henergy
  exact henergy.trans h.2.2.2.2
end WP.V5.Spectral.StockWeakSimilarity
