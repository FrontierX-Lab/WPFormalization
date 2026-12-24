import Papers.WP.Proof.Topology.Clutching.CircleDiskGauge

noncomputable section
namespace WP.CircleLift
open Set Topology
open scoped unitInterval

def intervalClampExtend (A : C(I,ℝ)) : C(ℝ,ℝ) :=
  A.comp ⟨Set.projIcc 0 1 zero_le_one,continuous_projIcc⟩

theorem intervalClampExtend_apply (A : C(I,ℝ)) (t : I) : intervalClampExtend A t = A t :=
  congrArg A (Set.projIcc_val zero_le_one t)

theorem intervalClampExtend_zero (A : C(I,ℝ)) : intervalClampExtend A 0 = A 0 := by
  simpa using intervalClampExtend_apply A (0:I)

theorem intervalClampExtend_one (A : C(I,ℝ)) : intervalClampExtend A 1 = A 1 := by
  simpa using intervalClampExtend_apply A (1:I)

def circleDescent (A : C(I,ℝ)) (hA : A 0 = A 1) : C(Circle,ℝ) :=
  (⟨AddCircle.liftIco (1:ℝ) 0 (intervalClampExtend A),
    AddCircle.liftIco_zero_continuous
      ((intervalClampExtend_zero A).trans (hA.trans (intervalClampExtend_one A).symm))
      (intervalClampExtend A).continuous.continuousOn⟩ : C(AddCircle (1:ℝ),ℝ)).comp
    (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ)≠0)).symm

theorem turnLoop_one_homeomorphCircle (t : I) :
    AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ)≠0) ((t:ℝ):AddCircle (1:ℝ)) = turnLoop 1 t := by
  rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
  simp [turnLoop]

theorem circleDescent_turnLoop (A : C(I,ℝ)) (hA : A 0=A 1) (t : I) :
    circleDescent A hA (turnLoop 1 t) = A t := by
  change AddCircle.liftIco (1:ℝ) 0 (intervalClampExtend A)
    ((AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ)≠0)).symm (turnLoop 1 t)) = A t
  rw [←turnLoop_one_homeomorphCircle,Homeomorph.symm_apply_apply]
  by_cases ht : (t:ℝ)<1
  · rw [AddCircle.liftIco_zero_coe_apply ⟨t.2.1,ht⟩,intervalClampExtend_apply]
  · have he : t = 1 := Subtype.ext (le_antisymm t.2.2 (not_lt.mp ht))
    subst t
    change AddCircle.liftIco (1:ℝ) 0 (intervalClampExtend A) ((1:ℝ):AddCircle (1:ℝ)) = A 1
    rw [AddCircle.coe_period]
    have hh := AddCircle.liftIco_zero_coe_apply (p:=(1:ℝ)) (f:=intervalClampExtend A)
      (show (0:ℝ) ∈ Ico 0 1 by norm_num)
    rw [AddCircle.coe_zero] at hh
    rw [hh]
    exact (intervalClampExtend_apply A 0).trans hA

theorem turnLoop_one_surjective : Function.Surjective (turnLoop 1) := by
  intro z
  let q := (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ)≠0)).symm z
  obtain ⟨t,ht,hq⟩ := (Set.ext_iff.mp (AddCircle.coe_image_Ico_eq (1:ℝ) 0) q).mpr (mem_univ q)
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,by simpa only [zero_add] using ht.2.le⟩
  refine ⟨⟨t,ht'⟩,?_⟩
  rw [←turnLoop_one_homeomorphCircle,hq]
  exact (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ)≠0)).apply_symm_apply z

end WP.CircleLift
