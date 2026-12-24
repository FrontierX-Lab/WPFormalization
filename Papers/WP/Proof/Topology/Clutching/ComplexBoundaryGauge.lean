import Papers.WP.Proof.Topology.Clutching.ComplexDiskExtension

noncomputable section
namespace WP.CircleLift
open Set Topology

def boundaryRatio (f g : C(Circle,ℂ)) (hg : ∀ z,g z≠0) : C(Circle,ℂ) :=
  ⟨fun z => f z/g z,f.continuous.div g.continuous hg⟩

theorem boundaryRatio_ne_zero (f g : C(Circle,ℂ)) (hf : ∀ z,f z≠0) (hg : ∀ z,g z≠0)
    (z : Circle) : boundaryRatio f g hg z ≠ 0 := div_ne_zero (hf z) (hg z)

theorem phaseMap_boundaryRatio (f g : C(Circle,ℂ)) (hf : ∀ z,f z≠0) (hg : ∀ z,g z≠0) :
    phaseMap (boundaryRatio f g hg) (boundaryRatio_ne_zero f g hf hg) =
      phaseMap f hf * (phaseMap g hg)⁻¹ := by
  apply DFunLike.ext
  intro z
  change phase (f z/g z) (div_ne_zero (hf z) (hg z)) = phase (f z) (hf z)*(phase (g z) (hg z))⁻¹
  rw [phase_div,div_eq_mul_inv]

theorem winding_boundaryRatio (f g : C(Circle,ℂ)) (hf : ∀ z,f z≠0) (hg : ∀ z,g z≠0) :
    winding (normalizedLoop (phaseMap (boundaryRatio f g hg) (boundaryRatio_ne_zero f g hf hg))) =
      winding (normalizedLoop (phaseMap f hf)) - winding (normalizedLoop (phaseMap g hg)) := by
  rw [phaseMap_boundaryRatio,winding_normalizedLoop_mul,winding_normalizedLoop_inv,sub_eq_add_neg]

/-- Equal covering winding is exactly the existence of an actual nowhere-zero disk gauge
whose boundary equals the ratio of the two original complex overlap functions. -/
theorem equal_winding_iff_ratio_disk_gauge (f g : C(Circle,ℂ))
    (hf : ∀ z,f z≠0) (hg : ∀ z,g z≠0) :
    winding (normalizedLoop (phaseMap f hf)) = winding (normalizedLoop (phaseMap g hg)) ↔
      ∃ F : C(ClosedDisk,ℂ),(∀ z,F z≠0) ∧ ∀ z,F (boundaryPoint z)=f z/g z := by
  have he := nonzero_complex_disk_extension_iff_winding_zero (boundaryRatio f g hg)
    (boundaryRatio_ne_zero f g hf hg)
  rw [winding_boundaryRatio,sub_eq_zero] at he
  exact he.symm

end WP.CircleLift
