import Papers.WP.Proof.Analysis.V5SourceLogKernelSeries
import Papers.WP.Proof.Analysis.V5SourcePhaseIntegral

noncomputable section
namespace WP.Analysis.V5
open Set Filter
open scoped Topology

def sourceEtaTail (x Q : ℂ → ℂ) (v : ℂ × ℂ) (e : ℂ) (m : ℕ) : ℂ :=
  if 2 ≤ m then (-1:ℂ)^(m-1)/(m:ℂ)*(Q v.2)⁻¹^m*(v.1-x v.2)^(m-2)*e^m else 0

def sourceEtaEquation (S x Q : ℂ → ℂ) (v : ℂ × ℂ) (e : ℂ) : ℂ :=
  sourceSecondIntegral S x v-e+v.2*∑' m : ℕ, sourceEtaTail x Q v e m

def sourceForwardPhase (x Q : ℂ → ℂ) (η : ℂ × ℂ → ℂ) (v : ℂ × ℂ) : ℂ :=
  v.1*(Q v.2+(v.1-x v.2)*η v)

lemma sourceEtaTail_shift (x Q : ℂ → ℂ) (v : ℂ × ℂ) (e : ℂ) (n : ℕ) :
    sourceEtaTail x Q v e (n+2) =
      (e/Q v.2)^2*((-1:ℂ)^(n+1)/(n+2:ℂ)*((v.1-x v.2)*e/Q v.2)^n) := by
  simp only [sourceEtaTail,show 2 ≤ n+2 by omega,ite_true,
    show n+2-1=n+1 by omega,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_ofNat]
  simp only [pow_add,div_pow,mul_pow,inv_pow]
  ring

lemma sourceEtaTail_hasSum (x Q : ℂ → ℂ) (v : ℂ × ℂ) (e : ℂ)
    (harg : ‖(v.1-x v.2)*e/Q v.2‖ < 1) :
    HasSum (sourceEtaTail x Q v e)
      ((e/Q v.2)^2*sourceLogKernel ((v.1-x v.2)*e/Q v.2)) := by
  have hs := (sourceLogKernel_hasSum _ harg).mul_left ((e/Q v.2)^2)
  have hshift : HasSum (fun n : ℕ => sourceEtaTail x Q v e (n+2))
      ((e/Q v.2)^2*sourceLogKernel ((v.1-x v.2)*e/Q v.2)) := by
    simpa only [sourceEtaTail_shift] using hs
  have hfull := (hasSum_nat_add_iff (f := sourceEtaTail x Q v e) 2).mp hshift
  simpa [Finset.sum_range_succ,sourceEtaTail] using hfull

end WP.Analysis.V5
