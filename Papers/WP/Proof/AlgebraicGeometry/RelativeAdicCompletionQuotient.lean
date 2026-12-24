import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Papers.WP.Proof.AlgebraicGeometry.RelativeAdicCompletionQuotientPowers
import Papers.WP.Proof.AlgebraicGeometry.RelativeNoetherianLocalCompletion

/-! Completion commutes with the actual closed-fibre quotient of a Noetherian local ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AdicCompletion IsLocalRing

namespace WP.AlgebraicGeometry

variable {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
  [IsNoetherianRing R] [IsNoetherianRing S]

local notation "Rc" => AdicCompletion (maximalIdeal R) R
local notation "Sc" => AdicCompletion (maximalIdeal S) S

private abbrev completeLocalMap (f : R →+* S) [IsLocalHom f] : Rc →+* Sc :=
  adicCompletionMap_of_map_le f (maximalIdeal R) (maximalIdeal S) (map_maximalIdeal_le f)

omit [IsNoetherianRing R] [IsNoetherianRing S] in
private theorem completeLocalMap_comp (f : R →+* S) [IsLocalHom f] :
    (completeLocalMap f).comp (algebraMap R Rc) = (algebraMap S Sc).comp f :=
  adicCompletionMap_of_map_le_comp_algebraMap f _ _ _

/-- A surjective local ring map induces a surjective map of the actual completions. -/
theorem localCompletionMap_surjective (f : R →+* S) [IsLocalHom f] (hf : Function.Surjective f) :
    Function.Surjective (completeLocalMap f) := by
  let F := completeLocalMap f
  have hImage : (maximalIdeal Rc).map F = maximalIdeal Sc := by
    rw [localCompletionMap_maximalIdeal, map_maximalIdeal_of_surjective f hf, AdicCompletion.maximalIdeal_eq_map]
  let : IsHausdorff ((maximalIdeal Rc).map F) Sc := hImage.symm ▸
    (inferInstance : IsHausdorff (maximalIdeal Sc) Sc)
  apply surjective_of_mk_map_comp_surjective (I := maximalIdeal Rc)
  rw [hImage]
  intro z
  obtain ⟨r, hr⟩ := (AdicCompletion.residueField_map_bijective S).2 z
  obtain ⟨s, rfl⟩ := residue_surjective r
  obtain ⟨r, rfl⟩ := hf s
  refine ⟨algebraMap R Rc r, ?_⟩
  change residue Sc (F (algebraMap R Rc r)) = z
  rw [show F (algebraMap R Rc r) = algebraMap S Sc (f r) from RingHom.congr_fun (completeLocalMap_comp f) r,
    ← ResidueField.map_residue]
  exact hr

/-- On actual maximal-adic completions, the kernel of a surjective local ring map is the extension of its original kernel. -/
theorem localCompletionMap_kernel_of_surjective (f : R →+* S) [IsLocalHom f] (hf : Function.Surjective f) :
    RingHom.ker (completeLocalMap f) = (RingHom.ker f).map (algebraMap R Rc) := by
  let F := completeLocalMap f
  let J := RingHom.ker f
  let K := J.map (algebraMap R Rc)
  have hK : K ≤ RingHom.ker F := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change F (algebraMap R Rc r) = 0
    rw [show F (algebraMap R Rc r) = algebraMap S Sc (f r) from RingHom.congr_fun (completeLocalMap_comp f) r,
      show f r = 0 from hr, _root_.map_zero]
  apply le_antisymm _ hK
  have hKmax : K ≤ maximalIdeal Rc := by
    have hproper : K ≠ ⊤ := ne_top_of_le_ne_top (RingHom.ker_ne_top F) hK
    exact IsLocalRing.le_maximalIdeal hproper
  let : IsNoetherianRing Rc := noetherianLocalCompletion_of_noetherian R
  let q : Rc →+* Rc ⧸ K := Ideal.Quotient.mk K
  let : Nontrivial (Rc ⧸ K) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal Rc).ne_top hKmax)
  let : IsLocalRing (Rc ⧸ K) := .of_surjective' q Ideal.Quotient.mk_surjective
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply IsHausdorff.haus (inferInstance : IsHausdorff (maximalIdeal (Rc ⧸ K)) (Rc ⧸ K))
  intro n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top,
    ← map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective, ← Ideal.map_pow]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) n x)
  have hfr : f r ∈ maximalIdeal S ^ n := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have heval := adicCompletionMap_of_map_le_eval f (maximalIdeal R) (maximalIdeal S) (map_maximalIdeal_le f) n x
    rw [← hr, Ideal.quotientMap_mk] at heval
    change AdicCompletion.evalₐ (maximalIdeal S) n (F x) = _ at heval
    rw [show F x = 0 from hx, _root_.map_zero] at heval
    exact heval.symm
  have hrSum : r ∈ maximalIdeal R ^ n ⊔ J := by
    rw [← map_maximalIdeal_of_surjective f hf, ← Ideal.map_pow] at hfr
    change r ∈ maximalIdeal R ^ n ⊔ (⊥ : Ideal S).comap f
    rw [← Ideal.comap_map_of_surjective f hf, Ideal.mem_comap]
    exact hfr
  have hdiff : x - algebraMap R Rc r ∈ maximalIdeal Rc ^ n := by
    rw [← localCompletion_eval_kernel R n]
    change AdicCompletion.evalₐ (maximalIdeal R) n (x - AdicCompletion.of (maximalIdeal R) R r) = 0
    rw [map_sub, AdicCompletion.evalₐ_of, hr, sub_self]
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hrSum
  have haRc : algebraMap R Rc a ∈ maximalIdeal Rc ^ n := by
    rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ ha
  have hbRc : algebraMap R Rc b ∈ K := Ideal.mem_map_of_mem _ hb
  have hsum : x = ((x - algebraMap R Rc r) + algebraMap R Rc a) + algebraMap R Rc b := by
    rw [add_assoc, ← map_add, hab, sub_add_cancel]
  change q x ∈ (maximalIdeal Rc ^ n).map q
  rw [hsum, map_add, show q (algebraMap R Rc b) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hbRc, add_zero]
  exact Ideal.mem_map_of_mem q ((maximalIdeal Rc ^ n).add_mem hdiff haRc)

/-- For a surjective local map, quotienting the completed source by the extended kernel gives exactly the completed target. -/
def localCompletionMap_quotientKernelEquiv (f : R →+* S) [IsLocalHom f] (hf : Function.Surjective f) :
    (Rc ⧸ (RingHom.ker f).map (algebraMap R Rc)) ≃+* Sc :=
  (Ideal.quotEquivOfEq (localCompletionMap_kernel_of_surjective f hf).symm).trans
    (RingHom.quotientKerEquivOfSurjective (localCompletionMap_surjective f hf))

/-- The completed quotient identification has the original ring map on actual coefficients. -/
theorem localCompletionMap_quotientKernelEquiv_mk (f : R →+* S) [IsLocalHom f] (hf : Function.Surjective f)
    (r : R) :
    localCompletionMap_quotientKernelEquiv f hf (Ideal.Quotient.mk _ (algebraMap R Rc r)) =
      algebraMap S Sc (f r) := by
  simp only [localCompletionMap_quotientKernelEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]
  exact RingHom.congr_fun (completeLocalMap_comp f) r

end WP.AlgebraicGeometry
