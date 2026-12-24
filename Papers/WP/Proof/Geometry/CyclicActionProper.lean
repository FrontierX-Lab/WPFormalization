import Papers.WP.Proof.Geometry.QuotientTubeDistance

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set
namespace WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open Classification
variable (A:SL(2,ℝ)) (hA : 2 < |Matrix.trace A.val|)
include hA

/-- Every actual hyperbolic cyclic action is free, including negative-trace
representatives; the central sign is already handled in coordinates_zpow. -/
theorem cyclic_isCancelSMul : IsCancelSMul (Subgroup.zpowers A) ℍ := by
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro γ z hz
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp γ.property
  have hc := congrArg (fun w:ℍ => (coordinates A hA w).2) hz
  change (coordinates A hA ((γ:SL(2,ℝ)) • z)).2=(coordinates A hA z).2 at hc
  rw [←hn,coordinates_zpow] at hc
  have hnL : (n:ℝ)*translationLength A=0 := by dsimp at hc;linarith
  have hn0 : n=0 := by
    have := (mul_eq_zero.mp hnL).resolve_right (ne_of_gt (translationLength_pos A hA))
    exact_mod_cast this
  apply Subtype.ext
  simpa [hn0] using hn.symm

/-- A genuine open identity neighborhood isolates the identity in the cyclic
subgroup, so its inherited matrix topology is discrete. -/
theorem cyclic_discreteTopology : DiscreteTopology (Subgroup.zpowers A) := by
  let z:ℍ := (coordinates A hA).symm (0,0)
  let shift : Subgroup.zpowers A → ℝ := fun γ =>
    (coordinates A hA (γ • z)).2-(coordinates A hA z).2
  have hc : Continuous shift := by
    apply Continuous.sub _ continuous_const
    exact continuous_snd.comp ((coordinates A hA).continuous.comp (by fun_prop))
  have hL := translationLength_pos A hA
  have he : shift ⁻¹' Ioo (-translationLength A) (translationLength A)={1} := by
    ext γ
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp γ.property
    have hs : shift γ=(n:ℝ)*translationLength A := by
      dsimp [shift]
      change (coordinates A hA ((γ:SL(2,ℝ)) • z)).2-_= _
      rw [←hn,coordinates_zpow]
      dsimp
      ring
    constructor
    · intro hγ
      change -translationLength A<shift γ ∧ shift γ<translationLength A at hγ
      rw [hs] at hγ
      have hlo : (-1:ℝ)<n := (mul_lt_mul_iff_right₀ hL).mp (by nlinarith [hγ.1])
      have hhi : (n:ℝ)<1 := (mul_lt_mul_iff_right₀ hL).mp (by nlinarith [hγ.2])
      have hlo' : (-1:ℤ)<n := by exact_mod_cast hlo
      have hhi' : n<(1:ℤ) := by exact_mod_cast hhi
      have hn0 : n=0 := by omega
      apply mem_singleton_iff.mpr
      apply Subtype.ext
      simpa [hn0] using hn.symm
    · rintro rfl
      change -translationLength A<shift 1 ∧ shift 1<translationLength A
      simp only [shift,one_smul,sub_self,neg_lt_zero]
      exact ⟨hL,hL⟩
  apply discreteTopology_of_isOpen_singleton_one
  rw [←he]
  exact isOpen_Ioo.preimage hc

end WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
