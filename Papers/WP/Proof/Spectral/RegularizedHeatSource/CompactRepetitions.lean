import Papers.WP.Proof.Spectral.RegularizedOrbitalTail.FullTail

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open scoped BigOperators MatrixGroups UpperHalfPlane Topology ENNReal
namespace WP.V5.Stage1.RegularizedHeat
open Set MeasureTheory WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

/-- Actual finite repeated catalogue, INCLUDING arbitrarily short cores.
The number of repetitions is computed from each actual positive period. -/
def actualRepetitions (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ≠⊤) (B : ℝ) : Finset ((Classes.Primitive Γ)×ℕ) := by
  classical
  exact (ActualSurface.shortClassesOfFiniteArea Γ hf B).biUnion
    (fun gamma=>(Finset.range (Nat.floor (B/Classes.length Γ gamma))).image
      (fun n : ℕ=>(gamma,n)))

lemma mem_actualRepetitions (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ≠⊤) (B : ℝ) (hB : 0≤B)
    (gamma : Classes.Primitive Γ) (n : ℕ) :
    (gamma,n)∈actualRepetitions Γ hf B ↔ ((n : ℝ)+1)*Classes.length Γ gamma≤B := by
  classical
  unfold actualRepetitions
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨delta,_,hp⟩
    rcases Finset.mem_image.mp hp with ⟨m,hm,he⟩
    have hd : delta=gamma := (Prod.mk.inj he).1
    have hn : m=n := (Prod.mk.inj he).2
    subst delta
    subst m
    have hle : n+1≤Nat.floor (B/Classes.length Γ gamma) := Finset.mem_range.mp hm
    have hreal : (n : ℝ)+1≤B/Classes.length Γ gamma := by
      exact_mod_cast (Nat.le_floor_iff (div_nonneg hB (Classes.length_pos Γ gamma).le)).mp hle
    exact (le_div_iff₀ (Classes.length_pos Γ gamma)).mp hreal
  · intro h
    refine ⟨gamma,?_,Finset.mem_image.mpr ⟨n,?_,rfl⟩⟩
    · apply (ActualSurface.mem_shortClassesOfFiniteArea Γ hf B gamma).mpr
      change Classes.length Γ gamma≤B
      have hp:=Classes.length_pos Γ gamma
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · apply Finset.mem_range.mpr
      have hr : (n : ℝ)+1≤B/Classes.length Γ gamma :=
        (le_div_iff₀ (Classes.length_pos Γ gamma)).mpr h
      have hn : n+1≤Nat.floor (B/Classes.length Γ gamma) := by
        apply (Nat.le_floor_iff (div_nonneg hB (Classes.length_pos Γ gamma).le)).mpr
        simpa only [Nat.cast_add,Nat.cast_one] using hr
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn

end WP.V5.Stage1.RegularizedHeat
