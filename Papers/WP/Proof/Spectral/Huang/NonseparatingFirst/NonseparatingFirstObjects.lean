import Papers.WP.Proof.Spectral.Huang.Classical.NonseparatingVolumeClassical
import Papers.WP.Proof.Geometry.Bridge

noncomputable section
namespace WP.V5.Spectral.NonseparatingFirstProof
open WP WP.External WP.V5.Spectral.RetainedProof Real

/-- The original physical boundary profile, including its removable zero. -/
def firstBoundaryProfile (x:ℝ) : ℝ := if x=0 then 1 else sinh (x/2)/(x/2)

/-- Source3.2 in the existing numerical WP volume model; no geometric volume
or actual inverse-limit coefficient is redefined. -/
def numericalNonseparatingKernel (P:PsiTheory)(g n:ℕ)(x:ℝ) : ℝ :=
  boundaryVolumeModel P (g-1) (n+2)
    (Fin.append (fun _:Fin n=>0) (fun _:Fin 2=>x))/volumeModel P g n

/-- Independently published Huang3.47, with real (2-n) and physical x. -/
def firstNonseparatingValue (n:ℕ)(x:ℝ) : ℝ :=
  ((2-(n:ℝ))*firstBoundaryProfile x*(cosh (x/2)+1)-cosh (x/2)^2)/Real.pi^2

lemma first_profile_squared (x:ℝ) : firstBoundaryProfile x^2=simpleLeadingKernel x := by
  unfold firstBoundaryProfile simpleLeadingKernel
  by_cases hx:x=0
  · simp only [ite_eq_left hx,one_pow]
  · rw [ite_eq_right hx,ite_eq_right hx]
    congr 1
    field_simp [hx]

lemma first_nonseparating_value_zero (n:ℕ) :
    firstNonseparatingValue n 0=(3-2*(n:ℝ))/Real.pi^2 := by
  simp only [firstNonseparatingValue,firstBoundaryProfile,ite_true,zero_div,cosh_zero,one_pow]
  ring

end WP.V5.Spectral.NonseparatingFirstProof
