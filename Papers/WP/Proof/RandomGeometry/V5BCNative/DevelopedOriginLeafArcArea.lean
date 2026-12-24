import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginLeafArcCircle
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRedArcArea

/-! Exact actual area above a horizontal window of each original folded
terminal red arc. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC.CyclicReroot

open Common WP.V5.Brownian.BC.Geometry OpeningHead VertexRoot FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Representation

/-- The original full-area law above any horizontal subwindow of a fixed
physical terminal red arm is its angular width times the exact normalized
vertical tail. The same physical lift and one-period quotient are used. -/
theorem actual_finiteLeaf_terminal_red_arm_window_probability
    (hBC : ClassicalBCOldRootDelaunay) (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (hN : 2 ≤ t.val.1.numLeaves) (i : LeafIndex t.val.1) :
    let R := F.realize t
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let Λ := finiteCofiniteGroup F t
    let P := finiteOriginUnitFrame t R
    let v := actualLeafVertex t.val i
    ∃ (a : Deck Γ) (b : R.cusps.lift.group) (Y : ℝ) (hY : 0 < Y),
      let B := inFrame P (b:SL(2,ℝ))
      let c := -(B 1 1)/(B 1 0)
      let r := 1/|B 1 0|
      let w (y : ℝ) := P⁻¹ • ((a:PSL2) • (R.geometry.atlas.chart v •
        (⟨⟨(1/2:ℝ),Y+Real.exp y⟩,add_pos hY (Real.exp_pos _)⟩:ℍ)))
      let ρ (y : ℝ) := (w y).re
      ∀ u v, u < v → Ioo u v ⊆ range ρ → Ioo u v ⊆ Ico (0:ℝ) 1 →
        ∃ α β : ℝ, 0 ≤ α ∧ α ≤ β ∧ β ≤ Real.pi ∧
          redArcAbscissas c r α β = Ioo u v ∧
          ∀ d : ℝ, 0 ≤ d →
            fullAreaUpstairsKernel Λ {z | P⁻¹ • finiteOriginLift F (t,z) ∈
              developedAbove (originRedHeight R.cusps.lift.group P) (Ioo u v) d} =
                (area Λ.val univ)⁻¹ * (ENNReal.ofReal (Real.exp (-d)) * ENNReal.ofReal (β-α)) := by
  intro R Γ Λ P vertex
  obtain ⟨a,b,Y,hY,_,_,hB,hRay⟩ := actual_finiteLeaf_terminal_ray_abscissa_monotone hBC F t hN i
  refine ⟨a,b,Y,hY,fun u v huv hRange hPeriod => ?_⟩
  let B := inFrame P (b:SL(2,ℝ))
  let H := originRedHeight R.cusps.lift.group P
  let w (y : ℝ) := P⁻¹ • ((a:PSL2) • (R.geometry.atlas.chart vertex •
    (⟨⟨(1/2:ℝ),Y+Real.exp y⟩,add_pos hY (Real.exp_pos _)⟩:ℍ)))
  let ρ (y : ℝ) := (w y).re
  have hActual (x : ℝ) (hx : x ∈ Ioo u v) :
      0 < H x ∧ (B 1 0*x+B 1 1)^2+(B 1 0*H x)^2 = 1 := by
    have hρ : x ∈ range ρ := hRange hx
    obtain ⟨s,rfl⟩ := hρ
    have he : (w s).im = H (ρ s) := (hRay s).1
    rw [←he]
    exact ⟨(w s).im_pos,(hRay s).2⟩
  obtain ⟨α,β,hα,hOrder,hβ,hS,_,hVolume⟩ := developedAbove_volume_of_physical_arc_circle
    B hB H u v huv (fun x hx => (hActual x hx).1) (fun x hx => (hActual x hx).2)
  refine ⟨α,β,hα,hOrder,hβ,hS,fun d hd => ?_⟩
  rw [finiteOrigin_actual_fullArea_developed_window_probability F t (Ioo u v)
    measurableSet_Ioo hPeriod d hd,hVolume d]

end WP.V5.Brownian.BC.CyclicReroot
