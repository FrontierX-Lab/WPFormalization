import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.DisjointTreeHolonomy

/-! Twist a true deck representation using directed weights on the same
upstairs tree, with the exact vertex conjugation for successive twists. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Local.CutTree

open SimpleGraph

universe u v w
variable {V : Type u} {K : Type v} {Γ : Type w} [Group K] [Group Γ]
  [MulAction Γ V] {T : SimpleGraph V}
  (hT : T.IsTree) (hAct : ∀ g : Γ, ∀ a b : V, T.Adj a b → T.Adj (g • a) (g • b))
  (ρ : Γ →* K) (w₀ : V → V → K)
  (hw : ∀ a b, T.Adj a b → w₀ b a = (w₀ a b)⁻¹)
  (hCov : ∀ d : Γ, ∀ a b, T.Adj a b → w₀ (d • a) (d • b) = ρ d * w₀ a b * (ρ d)⁻¹)

/-- The literal deck representation determined by the directed physical
transports, based at the selected original chamber. -/
def treeRetwistDeck (o : V) : Γ →* K :=
  treeActionHolonomy hT hAct w₀ hw (fun d _ => ρ d) (fun _ => ρ.map_one)
    (fun d e _ => ρ.map_mul d e) hCov o

theorem treeRetwistDeck_apply (o : V) (d : Γ) :
    treeRetwistDeck hT hAct ρ w₀ hw hCov o d = treePathProduct hT w₀ o (d • o) * ρ d := rfl

/-- Moving any original chamber and then applying its relative frame
agrees with the literal new deck action on the prior frame. -/
theorem treeRetwistDeck_vertex_transport (o v : V) (d : Γ) :
    treeRetwistDeck hT hAct ρ w₀ hw hCov o d * treePathProduct hT w₀ o v =
      treePathProduct hT w₀ o (d • v) * ρ d := by
  let hd : T →g T := ⟨fun z => d • z,fun ha => hAct d _ _ ha⟩
  have hp := treePathProduct_map hT w₀ hw hd (fun _ => ρ d) (hCov d) o v
  change treePathProduct hT w₀ (d • o) (d • v) =
    ρ d * treePathProduct hT w₀ o v * (ρ d)⁻¹ at hp
  rw [treeRetwistDeck_apply,treePathProduct_trans hT w₀ hw o (d • o) (d • v),hp]
  group

/-- Restricting the new representation to the actual stabilizer of
any chamber is its original representation conjugated by the path frame. -/
theorem treeRetwistDeck_fixed_vertex (o v : V) (d : Γ) (hd : d • v = v) :
    treeRetwistDeck hT hAct ρ w₀ hw hCov o d =
      treePathProduct hT w₀ o v * ρ d * (treePathProduct hT w₀ o v)⁻¹ := by
  have h := treeRetwistDeck_vertex_transport hT hAct ρ w₀ hw hCov o v d
  rw [hd] at h
  exact eq_mul_inv_of_mul_eq h

/-- The same chosen edge weights, based at another original chamber,
change the whole deck representation by one global conjugation. -/
theorem treeRetwistDeck_change_base (o v : V) (d : Γ) :
    treeRetwistDeck hT hAct ρ w₀ hw hCov o d = treePathProduct hT w₀ o v *
      treeRetwistDeck hT hAct ρ w₀ hw hCov v d * (treePathProduct hT w₀ o v)⁻¹ := by
  have h := treeRetwistDeck_vertex_transport hT hAct ρ w₀ hw hCov o v d
  rw [treePathProduct_trans hT w₀ hw o v (d • v),mul_assoc,
    ←treeRetwistDeck_apply hT hAct ρ w₀ hw hCov v d] at h
  exact eq_mul_inv_of_mul_eq h

/-- A later family's new conjugated weights are equivariant for the
actual first deformed deck representation. -/
theorem treeRetwistDeck_next_weight_equivariant (o : V) (w₁ : V → V → K)
    (h₁ : ∀ d : Γ, ∀ a b, T.Adj a b → w₁ (d • a) (d • b) = ρ d * w₁ a b * (ρ d)⁻¹) :
    let q := treePathProduct hT w₀ o
    let w a b := q a * w₁ a b * (q a)⁻¹
    let σ := treeRetwistDeck hT hAct ρ w₀ hw hCov o
    ∀ d : Γ, ∀ a b, T.Adj a b → w (d • a) (d • b) = σ d * w a b * (σ d)⁻¹ := by
  intro q w σ d a b hab
  change q (d • a) * w₁ (d • a) (d • b) * (q (d • a))⁻¹ =
    σ d * (q a * w₁ a b * (q a)⁻¹) * (σ d)⁻¹
  have h := treeRetwistDeck_vertex_transport hT hAct ρ w₀ hw hCov o a d
  change σ d * q a = q (d • a) * ρ d at h
  rw [h₁ d a b hab]
  calc
    _ = (q (d • a) * ρ d) * w₁ a b * (q (d • a) * ρ d)⁻¹ := by group
    _ = _ := by rw [←h]; group

#print axioms treeRetwistDeck_apply
#print axioms treeRetwistDeck_vertex_transport
#print axioms treeRetwistDeck_fixed_vertex
#print axioms treeRetwistDeck_change_base
#print axioms treeRetwistDeck_next_weight_equivariant

end WP.V5.Local.CutTree
