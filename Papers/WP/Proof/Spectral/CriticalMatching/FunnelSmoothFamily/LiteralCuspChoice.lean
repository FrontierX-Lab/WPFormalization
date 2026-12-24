import Papers.WP.Proof.Spectral.CriticalMatching.FunnelSmoothFamily.NormalizedCuspFrames
import Papers.WP.Proof.Spectral.Funnel.Cuffs.FreeCuffPrimitivity
import Papers.WP.Proof.Spectral.Funnel.PingPong.SourceFunnelGroup
import Papers.WP.Proof.Geometry.FiniteDeepCuspBoundary

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FunnelSmoothFamily
open Set WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Spectral.FunnelCuffProof WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel

/-- The literal A, as an element of the ORIGINAL full SL group. -/
def originalAElement (w : ℝ) : twoParabolicSLGroup w :=
  ⟨parabolicA w,Subgroup.subset_closure (by simp)⟩

theorem originalA_primitive_parabolic (w : ℝ) (hw : 2<w) :
    originalAElement w ∈ primitiveParabolics (twoParabolicSLGroup w) := by
  have hA : sourceHom w (FreeGroup.of true)=parabolicA w := by
    change FreeGroup.lift (sourceGenerator w) (FreeGroup.of true)=parabolicA w
    rw [FreeGroup.lift_apply_of]
    rfl
  have hne : originalAElement w≠1 := by
    intro he
    apply free_A_primitive.1
    apply sourceHom_injective w hw
    have he' := congrArg Subtype.val he
    change parabolicA w=1 at he'
    simpa only [hA,map_one] using he'
  refine ⟨hne,?_,?_⟩
  · change |Matrix.trace (parabolicA w).val|=2
    delta parabolicA
    norm_num [Matrix.trace_fin_two]
  · intro b m hm he
    have hb : (b:SL(2,ℝ))∈(sourceHom w).range := by
      rw [sourceHom_range]
      exact b.property
    obtain ⟨v,hv⟩ := hb
    apply free_A_primitive.2 v m hm
    apply sourceHom_injective w hw
    rw [map_pow,hv,hA]
    exact congrArg Subtype.val he

/-- A fixed generator-indexed ACTUAL primitive parabolic cusp, eliminating
an arbitrary choice of cusp class as the physical parameter varies. -/
def originalACusp (w : ℝ) (hw : 2<w) : ParabolicCuspClass (twoParabolicSLGroup w) :=
  Quotient.mk _ ⟨originalAElement w,originalA_primitive_parabolic w hw⟩

theorem originalACusp_region (w : ℝ) (hw : 2<w) (e : ℝ) :
    let := twoParabolicSLGroup_discrete w hw
    let := twoParabolicSLGroup_free w hw
    cuspClassRegionAt (twoParabolicSLGroup w) e (originalACusp w hw)=
      cuspRegion (twoParabolicSLGroup w) e (originalAElement w) := by
  let := twoParabolicSLGroup_discrete w hw
  let := twoParabolicSLGroup_free w hw
  rfl

end WP.V5.Stage1.FunnelSmoothFamily
