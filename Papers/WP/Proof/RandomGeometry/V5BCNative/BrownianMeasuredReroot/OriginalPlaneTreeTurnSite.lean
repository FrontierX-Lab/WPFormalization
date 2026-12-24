import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTurn

/-! Transport of the corner word under root rotation, at the actual
integer label of the new root. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open Visibility

theorem sites_terminal_graft (x : ℤ) (u : Forest) (i : Fin 3) (v : Forest) :
    ∃ f : Site → Site, Preserves f ∧
      sites (graft u i v .nil) x =
        sites u x ++ (sites v (offspring x i)).map f ++ [([], x)] := by
  induction u with
  | nil =>
    exact ⟨leftSite, ⟨leftSite_inj, fun _ => rfl⟩, by simp [graft, sites, rightSite,
      relabel, nextSiblingAddress]⟩
  | node j l r _ ih =>
    obtain ⟨f, hf, he⟩ := ih
    refine ⟨rightSite ∘ f, ⟨rightSite_inj.comp hf.1, hf.2⟩, ?_⟩
    rw [graft, sites, sites, he]
    simp only [List.map_append, List.map_map, List.cons_append, List.append_assoc,
      List.map_cons, List.map_nil]
    rfl

def changeSite (f : Site → Site) : Site → Site
  | ([], z) => f ([], z)
  | (0 :: t, z) => (t, z)
  | ((i + 1) :: t, z) => f (i :: t, z)

theorem changeSite_height {f : Site → Site} (hf : Preserves f) (a : Site) :
    (changeSite f a).2 = a.2 := by
  rcases a with ⟨_ | ⟨_ | i, t⟩, z⟩
  · exact hf.2 ([], z)
  · rfl
  · exact hf.2 (i :: t, z)

theorem turnRoot_sites (x : ℤ) (i : Fin 3) (l r : Forest) :
    ∃ f : Site → Site, (∀ v, (f v).2 = v.2) ∧
      sites (turnRoot (.node i l r)) (offspring x i) =
        (sites (.node i l r) x).tail.map f ++ [([], offspring x i)] := by
  obtain ⟨f, hf, he⟩ := sites_terminal_graft (offspring x i) l (backStep i) r
  have hl : changeSite f ∘ leftSite = id := by
    funext v
    rfl
  have hr : changeSite f ∘ rightSite = f := by
    funext v
    rcases v with ⟨_ | ⟨j, t⟩, z⟩ <;> rfl
  refine ⟨changeSite f, changeSite_height hf, ?_⟩
  rw [turnRoot, concatRoot_graft, he, offspring_back, sites]
  simp only [List.tail_cons, List.map_append, List.map_map, hl, hr, List.map_id]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
