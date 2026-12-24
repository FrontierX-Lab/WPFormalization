import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrientedCutHalfSideTransport
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutStabilizerKernelHolonomy

/-! The true lift of an oriented original cut stabilizer is independent
of the choices of primitive conjugators and local side comparisons. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.FN WP.V5.Local.RootClosed WP.V5.Stage1.CyclicUnfold

variable (Γ : SurfaceGroup) {r : ℕ} (cut : Fin r → PSLAxis Γ)
  (hS : IsSimpleCut Γ cut) (i₀ : Fin r)

local notation "V" => Vertex Γ cut

private theorem original_ordered_wall_frame_conjugacy (f : MulAut (Deck Γ))
    (δ : Fin r → Deck Γ) (hδ : ∀ i, f (cut i).deck = δ i * (cut i).deck * (δ i)⁻¹)
    (i : Fin r) (d : Deck Γ) :
    let a := d * (cut i).deck * d⁻¹
    let g := f d * δ i * d⁻¹
    f a = g * a * g⁻¹ := by
  dsimp only
  rw [map_mul,map_mul,map_inv,hδ]
  group

include hS i₀ in
/-- Fixing the true oriented cuffs fixes the orbit of each original piece. -/
theorem original_oriented_cut_transport_preserves_vertex_orbits
    (f : MulAut (Deck Γ)) (δ : Fin r → Deck Γ) (E : V ≃ V)
    (hSide : ∀ (i : Fin r) (d : Deck Γ) (v : V),
      (orderedLiftedWall Γ cut i d).val ⊆ frontier (componentRegion Γ cut v) →
      E v = (f d * δ i * d⁻¹) • v) (v : V) :
    ∃ d : Deck Γ, E v = d • v := by
  obtain ⟨L,hL⟩ := exists_incident_lifted_wall Γ cut hS i₀ v
  obtain ⟨i,d,hd⟩ := L.property
  have h : L = orderedLiftedWall Γ cut i d := Subtype.ext hd
  exact ⟨f d * δ i * d⁻¹,hSide i d v (h ▸ hL)⟩

include hS i₀ in
/-- The true chamber transport depends on the based automorphism only,
since any choice of primitive conjugator differs by a wall stabilizer. -/
theorem original_oriented_cut_transport_unique
    (f : MulAut (Deck Γ)) (δ η : Fin r → Deck Γ)
    (hδ : ∀ i, f (cut i).deck = δ i * (cut i).deck * (δ i)⁻¹)
    (hη : ∀ i, f (cut i).deck = η i * (cut i).deck * (η i)⁻¹)
    (E E' : V ≃ V)
    (hE : ∀ (i : Fin r) (d : Deck Γ) (v : V),
      (orderedLiftedWall Γ cut i d).val ⊆ frontier (componentRegion Γ cut v) →
      E v = (f d * δ i * d⁻¹) • v)
    (hE' : ∀ (i : Fin r) (d : Deck Γ) (v : V),
      (orderedLiftedWall Γ cut i d).val ⊆ frontier (componentRegion Γ cut v) →
      E' v = (f d * η i * d⁻¹) • v) :
    E = E' := by
  apply Equiv.ext
  intro v
  obtain ⟨L,hL⟩ := exists_incident_lifted_wall Γ cut hS i₀ v
  obtain ⟨i,d,hd⟩ := L.property
  have h : L = orderedLiftedWall Γ cut i d := Subtype.ext hd
  let a := d * (cut i).deck * d⁻¹
  let x := f d * δ i * d⁻¹
  let y := f d * η i * d⁻¹
  have hx : f a = x * a * x⁻¹ := original_ordered_wall_frame_conjugacy Γ cut f δ hδ i d
  have hy : f a = y * a * y⁻¹ := original_ordered_wall_frame_conjugacy Γ cut f η hη i d
  have hComm : Commute (y⁻¹ * x) a := by
    change (y⁻¹ * x) * a = a * (y⁻¹ * x)
    calc
      _ = y⁻¹ * (x * a * x⁻¹) * x := by group
      _ = y⁻¹ * (y * a * y⁻¹) * x := by rw [← hx,hy]
      _ = _ := by group
  have hPrim : NativePrimitive Γ a :=
    primitive_map (MulAut.conj d) (cut i).deck (axis_native_primitive Γ (cut i))
  have hPow := primitive_centralizer_mem Γ a hPrim (y⁻¹ * x) hComm.symm
  have hStab : y⁻¹ * x ∈ wallStabilizer Γ cut L := by
    rw [wallStabilizer_eq_primitive_zpowers Γ cut L i d hd]
    exact hPow
  have hFix := wallStabilizer_fixes_chamber Γ cut hS L (y⁻¹ * x) hStab v hL
  change (y⁻¹ * x) • v = v at hFix
  rw [hE i d v (h ▸ hL),hE' i d v (h ▸ hL)]
  change x • v = y • v
  have hxy : x = y * (y⁻¹ * x) := by group
  nth_rw 1 [hxy]
  rw [mul_smul,hFix]

end WP.V5.Local.CutTree
