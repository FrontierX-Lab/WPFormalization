import Papers.WP.Proof.Analysis.Painleve.ActualMeromorphicDiskSection
import Papers.WP.Proof.Analysis.Painleve.GermPathEnergy

noncomputable section
namespace WP.Analysis.PainleveGerms.SolutionGerm
open Set Filter
open scoped Topology

/-- A total map for evaluating a genuine section. The default is used only
outside its domain; every theorem below explicitly restricts to that domain. -/
def totalSection {U : Set ℂ} (F : C(U,SolutionGerm)) (g : SolutionGerm) (z : ℂ) : SolutionGerm := by
  classical
  exact if hz : z∈U then F ⟨z,hz⟩ else g

theorem totalSection_eq {U : Set ℂ} (F : C(U,SolutionGerm)) (g : SolutionGerm)
    {z : ℂ} (hz : z∈U) : totalSection F g z=F ⟨z,hz⟩ := by
  classical
  simp only [totalSection,dite_eq_left hz]

theorem totalSection_continuousOn {U : Set ℂ} (F : C(U,SolutionGerm)) (g : SolutionGerm) :
    ContinuousOn (totalSection F g) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert F.continuous using 1
  funext z
  exact totalSection_eq F g z.2

/-- Every actual continuous curve inside a genuine disk section has an actual
continuous solution-germ lift, with no path-lifting hypothesis. -/
theorem sectionPath_continuousOn {U : Set ℂ} (F : C(U,SolutionGerm)) (g : SolutionGerm)
    {γ : ℝ → ℂ} {S : Set ℝ} (hγ : ContinuousOn γ S) (hmap : MapsTo γ S U) :
    ContinuousOn (fun t => totalSection F g (γ t)) S :=
  (totalSection_continuousOn F g).comp hγ hmap

/-- The base curve derivative of the constructed section lift is its actual
prescribed derivative, including one-sided endpoints. -/
theorem sectionPath_base_derivative {U : Set ℂ} (F : C(U,SolutionGerm)) (g : SolutionGerm)
    (hpoint : ∀ z, (F z).point=(z : ℂ)) {γ : ℝ → ℂ} {S : Set ℝ} {t : ℝ} {d : ℂ}
    (hmap : MapsTo γ S U) (ht : t∈S) (hγ : HasDerivWithinAt γ d S t) :
    HasDerivWithinAt (fun s => (totalSection F g (γ s)).point) d S t := by
  apply hγ.congr
  · intro s hs
    rw [totalSection_eq F g (hmap hs)]
    exact hpoint _
  · rw [totalSection_eq F g (hmap ht)]
    exact hpoint _

/-- Circle paths in an actual returning disk have regular actual lifts and the
original energy variation bound. The bound is derived after constructing the
lift; it is not a premise about an unconstructed path. -/
theorem circle_section_energy_bound {p : ℂ} {s A D : ℝ} (hs : 0<s)
    (F : C(Metric.ball p (4*s),SolutionGerm)) (g : SolutionGerm)
    (hpoint : ∀ z, (F z).point=(z : ℂ))
    (hcircle : ∀ z : Metric.ball p (4*s), dist (z : ℂ) p=3*s →
      Regular (F z) ∧ ‖value (F z)‖≤A)
    {γ : ℝ → ℂ} {S : Set ℝ} {d : ℝ → ℂ} (hS : Convex ℝ S)
    (hγ : ∀ t∈S, HasDerivWithinAt γ (d t) S t)
    (hγcircle : ∀ t∈S, dist (γ t) p=3*s)
    (hspeed : ∀ t∈S, ‖d t‖≤D) {a b : ℝ} (ha : a∈S) (hb : b∈S) :
    ‖energyValue (totalSection F g (γ b))-energyValue (totalSection F g (γ a))‖≤12*A*D*‖b-a‖ := by
  have hmap : MapsTo γ S (Metric.ball p (4*s)) := by
    intro t ht
    simp only [Metric.mem_ball,hγcircle t ht]
    linarith
  have hcont : ContinuousOn γ S := fun t ht => (hγ t ht).continuousWithinAt
  apply energy_sub_bound hS (sectionPath_continuousOn F g hcont hmap) _
    (fun t ht => sectionPath_base_derivative F g hpoint hmap ht (hγ t ht)) _ hspeed ha hb
  · intro t ht
    rw [totalSection_eq F g (hmap ht)]
    exact (hcircle _ (hγcircle t ht)).1
  · intro t ht
    rw [totalSection_eq F g (hmap ht)]
    exact (hcircle _ (hγcircle t ht)).2

end WP.Analysis.PainleveGerms.SolutionGerm
