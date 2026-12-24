import Papers.WP.Proof.Local.BasedCarrier.AxisGeometry
import Mathlib.Algebra.Order.Floor.Ring

/-! Every point on a genuine axial cuff is a translate of one compact
period of that same axis. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.BasedCarrier

private theorem cuffAxis_zpow (g : PSL2) (a : ℝ → ℍ) (L : ℝ)
    (hAct : ∀ t, g • a t = a (t+L)) (k : ℤ) (t : ℝ) :
    g ^ k • a t = a (t+(k:ℝ)*L) := by
  have hInv (u) : g⁻¹ • a u = a (u-L) := by
    apply MulAction.injective g
    change g • (g⁻¹ • a u) = g • a (u-L)
    rw [smul_inv_smul,hAct,sub_add_cancel]
  induction k using Int.induction_on generalizing t with
  | zero => simp
  | succ n ih =>
    rw [zpow_add,zpow_one,mul_smul,hAct,ih]
    push_cast
    congr 1
    ring
  | pred n ih =>
    rw [zpow_sub,zpow_one,mul_smul,hInv,ih]
    push_cast
    congr 1
    ring

/-- The compact representatives are a literal one-period arc of the
original cuff axis. Every translating element is one of its powers. -/
theorem exists_compact_axial_representatives (g : PSL2) (hg : IsAxial g) :
    ∃ K : Set ℍ, IsCompact K ∧ K ⊆ axisSet g ∧
      ∀ z ∈ axisSet g, ∃ k : ℤ, ∃ w ∈ K, g ^ k • w = z := by
  obtain ⟨a,ha,L,hL,hAct⟩ := hg
  have hAxis := axisSet_eq_range g a ha L hL hAct
  refine ⟨a '' Icc 0 L,isCompact_Icc.image ha.continuous,?_,?_⟩
  · rw [hAxis]
    exact image_subset_range _ _
  · intro z hz
    rw [hAxis] at hz
    obtain ⟨t,rfl⟩ := hz
    let k : ℤ := ⌊t/L⌋
    let u := t - (k:ℝ)*L
    have h₀ : (k:ℝ)*L ≤ t := (le_div_iff₀ hL).mp (Int.floor_le _)
    have h₁ : t < ((k:ℝ)+1)*L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one _)
    have hu : u ∈ Icc 0 L := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
    refine ⟨k,a u,mem_image_of_mem a hu,?_⟩
    rw [cuffAxis_zpow g a L hAct]
    congr 1
    exact sub_add_cancel _ _

end WP.V5.Stage1.DisjointCarriers
