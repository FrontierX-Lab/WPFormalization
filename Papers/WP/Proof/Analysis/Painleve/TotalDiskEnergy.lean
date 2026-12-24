import Papers.WP.Proof.Analysis.Painleve.ActualDetourEnergy

noncomputable section
namespace WP.Analysis.PainleveGerms.SolutionGerm
open Set

/-- The same derived energy bound in a total-function presentation of the
actual disk sections. This form supports literal finite-family append; all
section properties remain explicitly restricted to their genuine open disks. -/
theorem actual_line_energy_bound_of_total_disks {n : ℕ} {c : Fin n → ℝ}
    {r R L A : ℝ} {z₀ d : ℂ}
    (hr : 0<r) (hrR : r<R) (hL : 0≤L) (hA : 0≤A) (hd : ‖d‖=1)
    (hmono : Monotone c) (hc : ∀ i, c i∈Icc 0 L)
    (hfirst : ∀ hn : 0<n, r≤c ⟨0,hn⟩)
    (hgap : ∀ (i : ℕ) (hi : i+1<n), r<c ⟨i+1,hi⟩-c ⟨i,by omega⟩)
    (hfull : ∀ i, c i+r≤L)
    (F : Fin n → ℂ → SolutionGerm)
    (hcont : ∀ i, ContinuousOn (F i) (Metric.ball (z₀+(c i : ℂ)*d) R))
    (hpoint : ∀ i z, z∈Metric.ball (z₀+(c i : ℂ)*d) R → (F i z).point=z)
    {Γ : ℝ → SolutionGerm} (hΓ : ContinuousOn Γ (Icc 0 L))
    (hbase : ∀ t∈Icc 0 L, (Γ t).point=z₀+(t : ℂ)*d)
    (hanchor : ∀ i, Γ (c i)=F i (z₀+(c i : ℂ)*d))
    (hcircle : ∀ i z, dist z (z₀+(c i : ℂ)*d)=r → Regular (F i z) ∧ ‖value (F i z)‖≤A)
    (hgood : ∀ t∈Icc 0 L, (∀ i, r≤dist (z₀+(t : ℂ)*d) (z₀+(c i : ℂ)*d)) →
      Regular (Γ t) ∧ ‖value (Γ t)‖≤A) :
    ‖energyValue (Γ L)-energyValue (Γ 0)‖≤12*A*Real.pi*L := by
  let F' : ∀ i, C(Metric.ball (z₀+(c i : ℂ)*d) R,SolutionGerm) :=
    fun i => ⟨fun z => F i z,(hcont i).domRestrict⟩
  exact actual_line_energy_bound_of_disks hr hrR hL hA hd hmono hc hfirst hgap hfull F'
    (fun i z => hpoint i z z.2) hΓ hbase hanchor (fun i z hz => hcircle i z hz) hgood

end WP.Analysis.PainleveGerms.SolutionGerm
