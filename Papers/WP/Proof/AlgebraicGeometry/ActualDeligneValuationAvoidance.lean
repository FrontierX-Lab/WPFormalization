import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedAddition

/-! A flat field point misses the marked divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

local notation:max "pt " R:max => Spec (CommRingCat.of R)
namespace Valuation

private theorem off_closed_dense {L : Type} [Field L] {X : Scheme.{0}}
    [NoetherianSpace X] (s : pt L ⟶ X) [Flat s]
    {E : Set X} (hE : IsClosed E) (h : Dense Eᶜ) :
    Disjoint (Set.range s) E := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨w,rfl⟩ hw
  let F := {W ∈ irreducibleComponents X | s w ∉ W}
  have hF : F.Finite := NoetherianSpace.finite_irreducibleComponents.subset fun _ h => h.1
  let U := (⋃₀ F)ᶜ
  have hClosed : IsClosed (⋃₀ F) := by
    rw [Set.sUnion_eq_biUnion]
    exact hF.isClosed_biUnion fun W hW => isClosed_of_mem_irreducibleComponents W hW.1
  have hU : IsOpen U := hClosed.isOpen_compl
  have hxU : s w ∈ U := fun ⟨W, hW, hxW⟩ => hW.2 hxW
  obtain ⟨z,hz,hz'⟩ := dense_iff_inter_open.mp h U hU ⟨s w,hxU⟩
  let W := irreducibleComponent z
  have hW := irreducibleComponent_mem_irreducibleComponents z
  have hwW : s w ∈ W := by
    by_contra hh
    exact hz ⟨W,⟨hW,hh⟩,mem_irreducibleComponent⟩
  let η := hW.1.genericPoint
  have hη : IsGenericPoint η W :=
    hW.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hW)
  obtain ⟨w',_,hw'⟩ := Flat.generalizingMap s (hη.specializes hwW)
  have he : η ∈ E := by rw [← hw',Subsingleton.elim w' w]; exact hw
  exact hz' ((hη.mem_closed_set_iff hE).mp he mem_irreducibleComponent)

theorem off_section {R L : Type} [Field R] [Field L] {g n : ℕ}
    (F : StableMarkedCurveFamily (pt R) g (n + 1)) (k : Fin (n + 1))
    (s : pt L ⟶ F.prestable.curve) [Flat s] :
    Disjoint (Set.range s) (Set.range (sectionAt F k)) := by
  let p := F.prestable.projection
  let _ : GeometricallyConnected p := F.prestable.connected
  let _ : IsProper p := F.prestable.proper
  let _ := LocallyOfFiniteType.isLocallyNoetherian p
  let _ := QuasiCompact.compactSpace_of_compactSpace p
  let _ : IsNoetherian F.prestable.curve := ⟨⟩
  have hc := (sectionAt F k).isClosedEmbedding.isClosed_range
  apply off_closed_dense s hc
  have hd := actualCurveSection_offSupport_dense p (sectionAt F k)
    (F.prestable.section_eq k) (fun y =>
      (F.prestable.geometricFibres ((pt R).residueField y)
        ((pt R).fromSpecResidueField y)).dimension)
  rwa [Scheme.Hom.support_ker, hc.closure_eq] at hd

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
