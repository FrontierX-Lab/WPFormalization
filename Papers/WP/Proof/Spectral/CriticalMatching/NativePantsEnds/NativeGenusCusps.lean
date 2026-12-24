import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsEnds.WholePantsNoncompact
import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsEnds.NoCuspCompact
import Papers.WP.Proof.Geometry.ActualFiniteCutOriginalBordered

noncomputable section
set_option autoImplicit false
universe u v
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.NativePantsEnds
open Set
open WP.External.HyperbolicPacking WP.External.PantsCluster
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- Exact finite physical area and full boundary count give the native
Euler equation. This does not yet exclude the compact one-holed torus. -/
theorem physical_area_boundary_genus_cusps (B : BorderedGeometry.{u,v})
    (hb : B.boundaries=1) (hArea : B.surface.area univ=ENNReal.ofReal (2*Real.pi)) :
    2*B.genus+B.cusps=2 := by
  have he := congrArg ENNReal.toReal (B.gauss_bonnet.symm.trans hArea)
  have hp : 0≤2*Real.pi := by positivity
  have hpn : 0≤2*Real.pi*(B.negativeEuler:ℝ) := mul_nonneg hp (Nat.cast_nonneg _)
  rw [ENNReal.toReal_ofReal hpn,ENNReal.toReal_ofReal hp] at he
  have hreal : (B.negativeEuler:ℝ)=1 := by
    apply mul_left_cancel₀ (a:=2*Real.pi) (by positivity)
    simpa only [mul_one] using he
  have hnat : B.negativeEuler=1 := by exact_mod_cast hreal
  have hEuler := B.euler_eq
  rw [hnat,hb] at hEuler
  omega

/-- WHOLE boundary-aware pants topology excludes the compact zero-cusp case,
so the SAME actual native group has two true cusps and native genus zero. -/
theorem native_genus_zero_two_cusps
    (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (F : Finset (Classes.Primitive Delta)) (z : ℍ) (hz : z∈cutOpen Delta F)
    (hf : OrbitSurface.area Delta univ≠⊤)
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c∈F,∀ d∈F,c≠d→Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (hp : HasPantsTopology (OriginalBD.borderedGeometry Delta F z hz hf hs hd))
    (hb : (OriginalBD.borderedGeometry Delta F z hz hf hs hd).boundaries=1)
    (hArea : (OriginalBD.borderedGeometry Delta F z hz hf hs hd).surface.area univ=
      ENNReal.ofReal (2*Real.pi)) :
    OriginalBD.geometricGenus Delta F z hz hf hs hd=0 ∧
      Nat.card (ParabolicCuspClass (pieceGroup Delta F z))=2 := by
  have hEq := physical_area_boundary_genus_cusps _ hb hArea
  change 2*OriginalBD.geometricGenus Delta F z hz hf hs hd+
    Nat.card (ParabolicCuspClass (pieceGroup Delta F z))=2 at hEq
  have hNC := hasPantsTopology_not_isCompact_univ _ hp
  have hPositive : 0<Nat.card (ParabolicCuspClass (pieceGroup Delta F z)) := by
    by_contra h
    have hzC : Nat.card (ParabolicCuspClass (pieceGroup Delta F z))=0 := by omega
    exact hNC (finite_cut_whole_compact_of_no_cusps Delta F z hz hf hs hd hzC)
  omega

end WP.V5.Stage1.NativePantsEnds
