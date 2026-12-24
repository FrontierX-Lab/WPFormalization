import Papers.WP.Proof.Analysis.Painleve.ArbitraryLineContinuation

noncomputable section
namespace WP.Analysis.PainleveGlobal
open Set PainleveGerms PainleveGerms.SolutionGerm unitInterval
open scoped Topology

/-- A radial path has a genuine lift, supplied by the proved finite-line
continuation theorem for actual meromorphic PI germs. -/
theorem exists_radial_germ_lift (g : SolutionGerm) (z : ℂ) :
    ∃ Γ : C(I,SolutionGerm), Γ 0=g ∧
      ∀ t : I, (Γ t).point=g.point+((t : ℝ) : ℂ)*(z-g.point) := by
  obtain ⟨Γ,h₀,hcont,hbase⟩ := PainleveLineContinuation.exists_actual_line_lift g (z-g.point) 1 (by norm_num)
  exact ⟨⟨fun t => Γ t,hcont.domRestrict⟩,h₀,fun t => hbase t t.2⟩

def radialLift (g : SolutionGerm) (z : ℂ) : C(I,SolutionGerm) :=
  (exists_radial_germ_lift g z).choose

theorem radialLift_initial (g : SolutionGerm) (z : ℂ) : radialLift g z 0=g :=
  (exists_radial_germ_lift g z).choose_spec.1

theorem radialLift_base (g : SolutionGerm) (z : ℂ) (t : I) :
    (radialLift g z t).point=g.point+((t : ℝ) : ℂ)*(z-g.point) :=
  (exists_radial_germ_lift g z).choose_spec.2 t

/-- The separated local homeomorphism theorem makes the independently
constructed radial lifts jointly continuous. No path-family continuity or
arbitrary-path lifting hypothesis is introduced. -/
theorem radialLift_joint_continuous (g : SolutionGerm) :
    Continuous (fun tz : I × ℂ => radialLift g tz.2 tz.1) := by
  let f : C(I × ℂ,ℂ) := ⟨fun tz => g.point+((tz.1 : ℝ) : ℂ)*(tz.2-g.point),by fun_prop⟩
  apply point_isLocalHomeomorph.continuous_lift point_isSeparatedMap f
  · funext tz
    exact radialLift_base g tz.2 tz.1
  · have he : (fun z => radialLift g z 0)=fun _ : ℂ => g := funext (radialLift_initial g)
    rw [he]
    exact continuous_const
  · intro z
    exact (radialLift g z).continuous

/-- The endpoint of the actual radial lift is a globally defined actual PI
germ over each complex point. -/
def globalSection (g : SolutionGerm) (z : ℂ) : SolutionGerm := radialLift g z 1

theorem globalSection_continuous (g : SolutionGerm) : Continuous (globalSection g) :=
  (radialLift_joint_continuous g).comp (continuous_const.prodMk continuous_id)

theorem globalSection_point (g : SolutionGerm) (z : ℂ) : (globalSection g z).point=z := by
  rw [globalSection,radialLift_base]
  change g.point+(1 : ℂ)*(z-g.point)=z
  ring

/-- The radial lift of the constant base path is the original full germ. This
retains pole data, not just the assigned value at the pole. -/
theorem globalSection_initial (g : SolutionGerm) : globalSection g g.point=g := by
  have he : (fun t : I => radialLift g g.point t)=(fun _ : I => g) :=
    lift_unique (radialLift g g.point).continuous continuous_const
      (by funext t; simp only [Function.comp_apply,radialLift_base,sub_self,mul_zero,add_zero])
      0 (radialLift_initial g g.point)
  exact congr_fun he 1

end WP.Analysis.PainleveGlobal
