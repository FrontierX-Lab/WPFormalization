import Papers.WP.Proof.Local.CutSlot.Budgets
import Papers.WP.Proof.Local.CutSlot.Twists
import Papers.WP.Proof.Local.CutSlot.Labellings
import Papers.WP.Proof.External.MirzakhaniIntegration

/-! A thin SAME-orbit adapter: the connectedness, Euler equation and stability
are the existing ordinary multicurve-topology fields for this literal cut.
The own geometric star-incidence bridge is still explicit, not postulated
inside a new source interface. No rooted integration identity is asserted. -/
noncomputable section
set_option autoImplicit false
universe u v w z
namespace WP.V5.Local.CutSlot
open WP.External
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

/-- Exact original allocation on the same actual ordered-multicurve orbit.
The exterior witness is produced from the source large-genus condition. -/
theorem actual_orbit_large_genus_allocation {g n r k : ℕ} (o : T.Orbit g n r)
    (c : Fin (T.cut o).components) (lab : Fin k ≃ CarrierSide (T.cut o) c)
    (hStar : ∀ e : Fin r, ∃ b : Fin 2, (T.cut o).edgeVertex (e,b)=c)
    (hLarge : (T.cut o).genus c+k < g) :
    ∃ hExterior : ∃ i : Fin k, oppositeVertex (T.cut o) c lab i ≠ c,
      (toSlotPattern (T.cut o) c lab hExterior).AdmissibleAllocation g n
        ((T.cut o).genus c) (cuspCount (T.cut o) c)
        (blockGenus (T.cut o) c lab) (blockCusps (T.cut o) c lab) :=
  large_genus_admissibleAllocation (T.cut o) c lab hStar (T.cut_connected o)
    (T.cut_stable o) g (T.cut_euler o) hLarge

/-- The same original cut has a positive-genus complementary vertex once
carrier genus plus its number of slots is below the ambient genus. -/
theorem actual_orbit_large_genus_positive_exterior {g n r k : ℕ} (o : T.Orbit g n r)
    (c : Fin (T.cut o).components) (lab : Fin k ≃ CarrierSide (T.cut o) c)
    (hStar : ∀ e : Fin r, ∃ b : Fin 2, (T.cut o).edgeVertex (e,b)=c)
    (hLarge : (T.cut o).genus c+k < g) :
    ∃ v : Fin (T.cut o).components, v ≠ c ∧ 0 < (T.cut o).genus v := by
  obtain ⟨v,hv,hpos⟩ := outside_positive_genus (T.cut o) c lab hStar
    (T.cut_connected o) g (T.cut_euler o) hLarge
  exact ⟨v,((mem_outsideVertices _ _ _ _).mp hv).1,hpos⟩

end WP.V5.Local.CutSlot
