import Papers.WP.Proof.Local.FullWindowGroups.Borel
import Papers.WP.Proof.Local.BallBorel.WindowFiniteness
import Papers.WP.Proof.Local.T0.RootedHolonomyWindows

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.WindowGroup
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial

/-- The COMPLETE actual group window, including identity and powers. It
is not the primitive Q_N configuration. Finiteness is fixed-group finiteness. -/
def actualFullWindow (Gamma : SurfaceGroup) (n : ℕ) : Configuration PSL2 := by
  classical
  exact ⟨(WP.V5.Local.BallBorel.finite_group_inter_window Gamma.val.group (n : ℝ)).toFinset⟩

@[simp] theorem mem_actualFullWindow (Gamma : SurfaceGroup) (n : ℕ) (a : PSL2) :
    a ∈ (actualFullWindow Gamma n).atoms ↔
      a ∈ Gamma.val.group ∧ displacement a ≤ (n : ℝ) := by
  classical
  simp [actualFullWindow,window]

theorem actual_full_window_relations (Gamma : SurfaceGroup) :
    FiniteWindowRelations (actualFullWindow Gamma) where
  restriction := by
    intro n m hnm a
    simp only [mem_actualFullWindow]
    constructor
    · rintro ⟨ha,hd⟩
      exact ⟨⟨ha,hd.trans (by exact_mod_cast hnm)⟩,hd⟩
    · rintro ⟨⟨ha,_⟩,hd⟩
      exact ⟨ha,hd⟩
  one := by simp
  inv := by
    intro n a ha
    rw [mem_actualFullWindow] at ha ⊢
    refine ⟨Gamma.val.group.inv_mem ha.1,?_⟩
    change dist UpperHalfPlane.I (a⁻¹ • UpperHalfPlane.I) ≤ _
    rw [WP.V5.RootedHolonomy.displacement_inv]
    exact ha.2
  mul := by
    intro n a b ha hb
    rw [mem_actualFullWindow] at ha hb ⊢
    refine ⟨Gamma.val.group.mul_mem ha.1 hb.1,?_⟩
    have ht : displacement (a*b) ≤ displacement a + displacement b := by
      change dist UpperHalfPlane.I ((a*b) • UpperHalfPlane.I) ≤
        dist UpperHalfPlane.I (a • UpperHalfPlane.I) + dist UpperHalfPlane.I (b • UpperHalfPlane.I)
      rw [mul_smul]
      exact (dist_triangle UpperHalfPlane.I (a • UpperHalfPlane.I) (a • (b • UpperHalfPlane.I))).trans
        (by rw [(isometry_smul ℍ a).dist_eq])
    have he : ((2*n : ℕ) : ℝ) = 2*(n : ℝ) := by push_cast;rfl
    rw [he]
    linarith [ha.2,hb.2]
  noTorsion := by
    intro n a ha m hm hp
    have hga := ((mem_actualFullWindow Gamma n a).mp ha).1
    have hpow : (⟨a,hga⟩ : Gamma.val.group)^m = 1 := by
      apply Subtype.ext
      simpa only [Subgroup.coe_pow,Subgroup.coe_one] using hp
    have he := Gamma.property.2 ⟨a,hga⟩ m hm hpow
    exact congrArg Subtype.val he

theorem actual_windows_reconstruct_group (Gamma : SurfaceGroup) :
    (reconstructedSurfaceGroup (actualFullWindow Gamma) (actual_full_window_relations Gamma)).val.group =
      Gamma.val.group := by
  ext a
  constructor
  · rintro ⟨n,hn⟩
    exact ((mem_actualFullWindow Gamma n a).mp hn).1
  · intro ha
    obtain ⟨n,hn⟩ := exists_nat_ge (displacement a)
    exact ⟨n,(mem_actualFullWindow Gamma n a).mpr ⟨ha,hn⟩⟩

theorem states_eq_of_groups_eq (S T : SubgroupState) (h : S.group=T.group) : S=T := by
  cases S with
  | mk S =>
    cases T with
    | mk T =>
      congr 1
      apply SetLike.coe_injective
      exact congrArg (fun G : Subgroup PSL2 => (G : Set PSL2)) h

theorem actual_windows_reconstruct_surface (Gamma : SurfaceGroup) :
    reconstructedSurfaceGroup (actualFullWindow Gamma) (actual_full_window_relations Gamma) = Gamma := by
  apply Subtype.ext
  exact states_eq_of_groups_eq _ _ (actual_windows_reconstruct_group Gamma)

end WP.V5.Local.WindowGroup
