import Papers.WP.Proof.Local.RootClosed.ClassicalTree

/-! Root closure is PROVED for the actual multiwall component stabilizer.
The generic ordinary tree power-elliptic input contains no such conclusion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.RootClosed
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CommonVertex

variable (Gamma : SurfaceGroup) {r : ℕ} (cut : Fin r → PSLAxis Gamma)

theorem componentStabilizer_root_closed (hs : IsSimpleCut Gamma cut)
    (c : Vertex Gamma cut) (a : Deck Gamma) (m : ℕ) (hm : 0 < m)
    (hp : a^m ∈ componentStabilizer Gamma cut c) : a ∈ componentStabilizer Gamma cut c := by
  obtain ⟨hT,hAdj,hInv,hEdge,hWalls⟩ := CutTree.Classical.dual_cut_tree Gamma cut hs
  obtain ⟨w,hw⟩ := ClassicalTree.exists_fixed_vertex_of_power_fixed _ hT (componentAction Gamma cut)
    hAdj hInv a m hm c hp
  by_cases he : c = w
  · exact he.symm ▸ hw
  have hwNative : a • w = w := hw
  have hPow (n : ℕ) : componentAction Gamma cut (a^n) w = w := by
    change (a^n) • w = w
    induction n with
    | zero => simpa only [pow_zero] using one_smul (Deck Gamma) w
    | succ n ih => rw [pow_succ,mul_smul,hwNative,ih]
  obtain ⟨z,hcz,hfixed⟩ := first_neighbor_fixed (dualGraph Gamma cut) hT c w he
  have hz := hfixed (actionGraphIso Gamma cut (a^m) hAdj) hp (hPow m)
  have hpe : a^m ∈ edgeStabilizer Gamma cut c z := ⟨hp,hz⟩
  obtain ⟨i,g,hEq⟩ := hEdge c z hcz
  rw [hEq] at hpe
  have hPrim : NativePrimitive Gamma (g*(cut i).deck*g⁻¹) :=
    primitive_map (MulAut.conj g) (cut i).deck (axis_native_primitive Gamma (cut i))
  have hae : a ∈ edgeStabilizer Gamma cut c z := by
    rw [hEq]
    exact primitive_cyclic_root_closed Gamma _ a hPrim m hm hpe
  exact hae.1

end WP.V5.Local.RootClosed
