import Papers.WP.Proof.Local.CuspLabels.Peripheral

noncomputable section
set_option autoImplicit false
namespace WP.V5.Local.CuspLabels
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN

/-- Only a literal label bijection changes. All actual generators/classes and
all ordinary peripheral completeness conditions are retained. -/
def reindexPeripheral {Gamma : SurfaceGroup} {a b : ℕ} (P : PeripheralSystem Gamma b)
    (e : Fin a ≃ Fin b) : PeripheralSystem Gamma a where
  generator i := P.generator (e i)
  parabolic i := P.parabolic (e i)
  primitive i := P.primitive (e i)
  distinct i j hij := P.distinct (e i) (e j) (fun he => hij (e.injective he))
  complete p := by
    rw [P.complete]
    constructor
    · rintro ⟨j,g,k,hk,hp⟩
      exact ⟨e.symm j,g,k,hk,by simpa only [e.apply_symm_apply] using hp⟩
    · rintro ⟨i,g,k,hk,hp⟩
      exact ⟨e i,g,k,hk,hp⟩

end WP.V5.Local.CuspLabels
