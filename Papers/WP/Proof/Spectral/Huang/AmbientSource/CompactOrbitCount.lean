import Papers.WP.Proof.Geometry.HyperbolicBoundedDeckElements
import Math.Geometry.HyperbolicModel

/-! Uniform finite native displacement counts on a compact region of the
actual quotient, as used in Bruin's local cutoff mass estimate. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.AmbientSpectral

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FreeLoops
open Set Metric
open scoped UpperHalfPlane MatrixGroups

private theorem displacement_le_of_near (Γ : Subgroup SL(2,ℝ)) (z w : ℍ) (a : Γ) :
    dist z ((a : SL(2,ℝ)) • z) ≤ dist w ((a : SL(2,ℝ)) • w)+2*dist z w := by
  have h₁ := dist_triangle z w ((a : SL(2,ℝ)) • z)
  have h₂ := dist_triangle w ((a : SL(2,ℝ)) • w) ((a : SL(2,ℝ)) • z)
  rw [(isometry_smul ℍ (a : SL(2,ℝ))).dist_eq,dist_comm w z] at h₂
  linarith only [h₁,h₂]

private theorem displacement_conj (Γ : Subgroup SL(2,ℝ)) (w : ℍ) (a b : Γ) :
    dist ((a : SL(2,ℝ)) • w)
        (((a*b*a⁻¹ : Γ):SL(2,ℝ)) • ((a : SL(2,ℝ)) • w)) =
      dist w ((b : SL(2,ℝ)) • w) := by
  simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul,
    (isometry_smul ℍ (a : SL(2,ℝ))).dist_eq]

/-- The bound includes every native lift of every point of the actual
compact set, with the original group element count. -/
theorem compact_native_displacement_count_bound (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ]
    (K : Set (OrbitSurface Γ)) (hK : IsCompact K) (R : ℝ) :
    ∃ N : ℕ, ∀ w : ℍ, OrbitSurface.projection Γ w ∈ K →
      Nat.card {a : Γ // dist w ((a : SL(2,ℝ)) • w) ≤ R} ≤ N := by
  classical
  let U := fun x : ℍ => OrbitSurface.projection Γ '' ball x 1
  have hOpen (x : ℍ) : IsOpen (U x) :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _ isOpen_ball
  have hCover : K ⊆ ⋃ x, U x := by
    intro p _
    obtain ⟨x,rfl⟩ := OrbitSurface.projection_surjective Γ p
    exact mem_iUnion.mpr ⟨x,⟨x,mem_ball_self zero_lt_one,rfl⟩⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U hOpen hCover
  let F := fun x : ℍ => {a : Γ | dist x ((a : SL(2,ℝ)) • x) ≤ R+2}
  refine ⟨∑ x ∈ s, Nat.card (F x),?_⟩
  intro z hz
  obtain ⟨x,hxs,y,hy,hProj⟩ := mem_iUnion₂.mp (hs hz)
  obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff Γ y z).mp hProj
  let : Finite (F x) := finite_bounded_deck_displacement Γ x (R+2)
  let e := (MulAut.conj a).toEquiv
  let f : {b : Γ // dist z ((b : SL(2,ℝ)) • z) ≤ R} → F x := fun b =>
    ⟨e.symm b.val,by
      have hb := displacement_conj Γ y a (e.symm b.val)
      have ha' : (a : SL(2,ℝ)) • y = z := ha
      change dist ((a : SL(2,ℝ)) • y) ((e (e.symm b.val) : SL(2,ℝ)) • ((a : SL(2,ℝ)) • y)) = _ at hb
      rw [ha',e.apply_symm_apply] at hb
      have hD := displacement_le_of_near Γ x y (e.symm b.val)
      have hy' : dist x y < 1 := by simpa only [mem_ball,dist_comm] using hy
      change dist x ((e.symm b.val : SL(2,ℝ)) • x) ≤ R+2
      linarith only [hD,hy',hb,b.property]⟩
  apply (Nat.card_le_card_of_injective f (by
    intro b c h
    apply Subtype.ext
    exact e.symm.injective (congrArg Subtype.val h))).trans
  exact Finset.single_le_sum (fun x _ => Nat.zero_le (Nat.card (F x))) hxs

end WP.V5.AmbientSpectral
