import Papers.WP.Proof.Local.RankTwo.HomologyCoordinates
import Mathlib.RingTheory.Noetherian.Orzech

/-! Integer detecting characters give a marking of the same Abelianization. -/

noncomputable section

namespace WP.V5.Local.RankTwo

variable {G : Type*} [Group G]

/-- On an already rank-two integral Abelianization, two integer characters
taking a pair of actual group elements to the coordinate unit vectors give
another marking with exactly the values of those original characters. -/
theorem h1Marking_of_detecting_characters (e₀ : H1Marking G)
    (f : G →* Multiplicative (ℤ × ℤ)) (a b : G)
    (ha : (f a).toAdd = (1,0)) (hb : (f b).toAdd = (0,1)) :
    ∃ e : H1Marking G, ∀ g, e (Abelianization.of g) = f g := by
  let L := Abelianization.lift f
  have hFS : Function.Surjective f := by
    intro z
    refine ⟨a ^ z.toAdd.1 * b ^ z.toAdd.2,?_⟩
    change (f (a ^ z.toAdd.1 * b ^ z.toAdd.2)).toAdd = z.toAdd
    rw [map_mul,map_zpow,map_zpow,toAdd_mul,toAdd_zpow,toAdd_zpow,ha,hb]
    ext <;> simp
  have hLS : Function.Surjective L := by
    intro z
    obtain ⟨g,hg⟩ := hFS z
    exact ⟨Abelianization.of g,hg⟩
  let M : (ℤ × ℤ) →+ (ℤ × ℤ) := {
    toFun z := (L (e₀.symm (Multiplicative.ofAdd z))).toAdd
    map_zero' := by simp
    map_add' x y := by
      rw [←toAdd_mul,←map_mul,←map_mul]
      rfl }
  have hMS : Function.Surjective M := by
    intro z
    obtain ⟨y,hy⟩ := hLS (Multiplicative.ofAdd z)
    refine ⟨(e₀ y).toAdd,?_⟩
    change (L (e₀.symm (e₀ y))).toAdd = z
    rw [e₀.symm_apply_apply,hy]
    rfl
  have hMI : Function.Injective M :=
    IsNoetherian.injective_of_surjective_endomorphism M.toIntLinearMap hMS
  have hLI : Function.Injective L := by
    intro x y hxy
    apply e₀.injective
    have hh : M (e₀ x).toAdd = M (e₀ y).toAdd := by
      change (L (e₀.symm (e₀ x))).toAdd = (L (e₀.symm (e₀ y))).toAdd
      rw [e₀.symm_apply_apply,e₀.symm_apply_apply,hxy]
    exact congrArg Multiplicative.ofAdd (hMI hh)
  exact ⟨MulEquiv.ofBijective L ⟨hLI,hLS⟩,fun _ => rfl⟩

end WP.V5.Local.RankTwo
