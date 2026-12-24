import Papers.WP.Proof.Local.CuspLabels.UniqueVertex

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CuspLabels
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.FN

/-- A genuine conjugator between primitive nonaxial elements carried by the
SAME actual component must preserve that component. This prevents distinct
intrinsic cusps from merging into one ambient cusp class. -/
theorem nonaxial_conjugator_mem (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)
    (hs : IsSimpleCut Gamma cut) (c : Vertex Gamma cut) (p q g : Deck Gamma)
    (hp : IsPrimitiveDeck Gamma p) (hpn : ¬IsAxial (p : PSL2))
    (hpc : p ∈ componentStabilizer Gamma cut c) (hqc : q ∈ componentStabilizer Gamma cut c)
    (he : q = g*p*g⁻¹ ∨ q = g*p⁻¹*g⁻¹) : g ∈ componentStabilizer Gamma cut c := by
  let _ : MulAction (Deck Gamma) (Vertex Gamma cut) := vertexMulAction Gamma cut
  have hqc' : q • c = c := hqc
  have hpgi : p ∈ componentStabilizer Gamma cut (g⁻¹ • c) := by
    change p • (g⁻¹ • c) = g⁻¹ • c
    have hh := congrArg (fun z => g⁻¹ • z) hqc'
    rcases he with he | he
    · rw [he] at hh
      simpa only [mul_smul,inv_smul_smul] using hh
    · rw [he] at hh
      have hi : p⁻¹ • (g⁻¹ • c) = g⁻¹ • c := by
        simpa only [mul_smul,inv_smul_smul] using hh
      calc
        p • (g⁻¹ • c) = p • (p⁻¹ • (g⁻¹ • c)) := congrArg (fun z => p • z) hi.symm
        _ = g⁻¹ • c := smul_inv_smul p _
  have hv := primitive_nonaxial_vertex_unique Gamma cut hs p hp hpn c (g⁻¹ • c) hpc hpgi
  have hm : g⁻¹ ∈ componentStabilizer Gamma cut c := hv.symm
  simpa only [inv_inv] using (componentStabilizer Gamma cut c).inv_mem hm

end WP.V5.Local.CuspLabels
