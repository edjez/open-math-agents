import OMAStatements.S_mo_364816

open OMA.S_mo_364816

#eval [(enumerate (Finset.univ : Relation 4) false).length,
  (enumerate (∅ : Relation 4) false).length,
  (enumerate ({(0, 1, 2, 3)} : Relation 4) false).length,
  (enumerate ({(0, 1, 2, 3), (1, 0, 2, 3)} : Relation 4) false).length]
