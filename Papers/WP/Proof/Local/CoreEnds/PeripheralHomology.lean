import Papers.WP.Proof.Local.CoreEnds.Definitions

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CoreEnds
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.RankTwo

theorem pants_peripheral_h1 (Gamma : SurfaceGroup) (P : PantsCoreMarking Gamma)
    (g : Deck Gamma) (hg : CorePeripheral Gamma g) : PantsPeripheral (h1coords P.h1 g) := by
  obtain ⟨i,b,k,he⟩ := P.exhaustive g hg
  rw [he, h1coords_conjugate_power]
  have hh : h1coords P.h1 (P.ends i).generator =
      (((pantsBoundaryH1 i).1 : ℚ), ((pantsBoundaryH1 i).2 : ℚ)) := by
    simp only [h1coords, P.boundaryH1]
  rw [hh]
  fin_cases i <;> simp [PantsPeripheral, pantsBoundaryH1]

theorem torus_peripheral_h1 (Gamma : SurfaceGroup) (P : TorusCoreMarking Gamma)
    (g : Deck Gamma) (hg : CorePeripheral Gamma g) : h1coords P.h1 g = 0 := by
  obtain ⟨i,b,k,he⟩ := P.exhaustive g hg
  rw [he, h1coords_conjugate_power]
  have hh : h1coords P.h1 (P.ends i).generator = 0 := by
    simp [h1coords, P.boundaryH1]
  rw [hh, smul_zero]

end WP.V5.Local.CoreEnds
