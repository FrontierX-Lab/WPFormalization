import Papers.WP.Proof.Spectral.NormalWeakH1RealForm.RealForm
import Papers.WP.Proof.Spectral.NormalWeakH1.Synthesis
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace WP.V5.Spectral.WeakRealForm

/-- Actual L2 quotient map of the original raw real-function subspace. -/
def massMap {M : Type*} [MeasurableSpace M] (mu : Measure M)
    (T : Submodule ℝ (M→ℝ)) (hM : ∀ f : T, MemLp f.val 2 mu) :
    T→ₗ[ℝ]Lp ℝ 2 mu where
  toFun f := (hM f).toLp f.val
  map_add' f g := (hM f).toLp_add (hM g)
  map_smul' a f := (hM f).toLp_const_smul a

theorem massMap_injective {M : Type*} [MeasurableSpace M] (mu : Measure M)
    (T : Submodule ℝ (M→ℝ)) (hM : ∀ f : T, MemLp f.val 2 mu)
    (hDetect : ∀ f : T, f.val=ᵐ[mu]0 → f=0) :
    Function.Injective (massMap mu T hM) := by
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm ?_ bot_le
  intro f hf
  apply hDetect f
  change (hM f).toLp f.val=0 at hf
  exact (hM f).coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hf)

/-- Gram orthogonalization takes place in the SAME actual mass L2,
then pulls each vector back to the original raw-function space. -/
theorem exists_mass_orthonormal_basis {M : Type*} [MeasurableSpace M]
    (mu : Measure M) (T : Submodule ℝ (M→ℝ)) [FiniteDimensional ℝ T]
    (hM : ∀ f : T, MemLp f.val 2 mu)
    (hDetect : ∀ f : T, f.val=ᵐ[mu]0 → f=0) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ T)) ℝ T,
      Orthonormal ℝ (fun i=>massMap mu T hM (b i)) := by
  let J := massMap mu T hM
  have hi := massMap_injective mu T hM hDetect
  let e := LinearEquiv.ofInjective J hi
  let q := stdOrthonormalBasis ℝ (LinearMap.range J)
  have hd : Module.finrank ℝ (LinearMap.range J)=Module.finrank ℝ T :=
    LinearMap.finrank_range_of_inj hi
  let b := q.toBasis.map e.symm
  let b' := b.reindex (finCongr hd)
  refine ⟨b',?_⟩
  have hq := q.orthonormal.comp_linearIsometry (LinearMap.range J).subtypeₗᵢ
  have heq (i : Fin (Module.finrank ℝ T)) :
      J (b' i)=(q ((finCongr hd).symm i)).val := by
    dsimp only [b',b]
    rw [Module.Basis.reindex_apply,Module.Basis.map_apply]
    exact LinearEquiv.ofInjective_symm_apply J _
  change Orthonormal ℝ (fun i=>J (b' i))
  simp_rw [heq]
  exact hq.comp (finCongr hd).symm (finCongr hd).symm.injective

end WP.V5.Spectral.WeakRealForm
