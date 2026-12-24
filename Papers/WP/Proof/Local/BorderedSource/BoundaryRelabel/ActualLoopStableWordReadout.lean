import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCutGraphGeneration

/-! The original HNN stable letters between two chosen incident shores
are literal signed transition words up to their same based vertex group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree

variable (Γ : SurfaceGroup) {n : ℕ} (A : Fin n → PSLAxis Γ) (hA : IsSimpleCut Γ A)

local notation "V" => Vertex Γ A
local notation "G" => Deck Γ
local notation "W" => LiftedWall Γ A
local notation "R[" c "]" => CutTree.componentRegion Γ A c

include hA in
/-- A normalized original loop seam determines the complete original
stable-letter coset on every actual lift of that same physical wall. -/
theorem original_loop_stable_word_of_adjacent_wall
    (c : V) (seam d : G) (L₀ : W)
    (hne : c ≠ seam • c) (hC : L₀.val ⊆ frontier R[c]) (hS : L₀.val ⊆ frontier R[seam • c])
    (u v : V) (huv : u ≠ v)
    (hU : (moveWall Γ A d L₀).val ⊆ frontier R[u])
    (hV : (moveWall Γ A d L₀).val ⊆ frontier R[v]) :
    ∃ (k : G) (rev : Bool), u = k • c ∧
      (if rev then moveWall Γ A (k * seam⁻¹) L₀ else moveWall Γ A k L₀) =
        moveWall Γ A d L₀ ∧
      (∀ g : G, g ∈ componentStabilizer Γ A u → k⁻¹ * g * k ∈ componentStabilizer Γ A c) ∧
      ∀ g : G, g • u = v →
        ∃ a : componentStabilizer Γ A c, k⁻¹ * g * k = (if rev then seam⁻¹ else seam) * a.val := by
  have hL := moveWall_frontier Γ A d L₀ hC
  have hR := moveWall_frontier Γ A d L₀ hS
  have hn : d • c ≠ d • (seam • c) := fun h => hne ((componentAction Γ A d).injective h)
  have hPairs := same_wall_neighbor_pairs Γ A hA (moveWall Γ A d L₀)
    huv hn hU hV hL hR
  have finish (k step : G) (hk : u = k • c) (hstep : v = (k * step) • c) :
      (∀ g : G, g ∈ componentStabilizer Γ A u → k⁻¹ * g * k ∈ componentStabilizer Γ A c) ∧
      ∀ g : G, g • u = v →
        ∃ a : componentStabilizer Γ A c, k⁻¹ * g * k = step * a.val := by
    constructor
    · intro g hg
      change g • u = u at hg
      change ((k⁻¹ * g * k) : G) • c = c
      rw [mul_smul,mul_smul,←hk,hg,hk,inv_smul_smul]
    · intro g hg
      let a : G := step⁻¹ * (k⁻¹ * g * k)
      have ha : a ∈ componentStabilizer Γ A c := by
        change (step⁻¹ * (k⁻¹ * g * k)) • c = c
        rw [mul_smul,mul_smul,mul_smul,←hk,hg,hstep,mul_smul,inv_smul_smul,inv_smul_smul]
      exact ⟨⟨a,ha⟩,by change k⁻¹ * g * k = step * (step⁻¹ * (k⁻¹ * g * k)); group⟩
  rcases hPairs with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · have h₁' : v = (d*seam) • c := h₁.trans (mul_smul d seam c).symm
    obtain ⟨hV,hG⟩ := finish d seam h₀ h₁'
    exact ⟨d,false,h₀,rfl,hV,fun g hg => hG g hg⟩
  · let k := d * seam
    have h₀' : u = k • c := h₀.trans (mul_smul d seam c).symm
    have he : k * seam⁻¹ = d := by dsimp only [k]; group
    have h₁' : v = (k*seam⁻¹) • c := by rwa [he]
    obtain ⟨hV,hG⟩ := finish k seam⁻¹ h₀' h₁'
    exact ⟨k,true,h₀',by simp only [ite_true,he],hV,fun g hg => hG g hg⟩

#print axioms original_loop_stable_word_of_adjacent_wall

end WP.V5.BoundaryRelabelProposal
