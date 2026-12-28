# Adapted from l2-extension-lean, ba3c269. Select the shared geometry library.
"""Package inventory and permitted axioms for the verification scripts."""

PROJECTS = ["ComplexGeometry"]
VENDORED = ["PaperLib", "TauCeti"]
ADAPTED = ["CompactSections"]
IMPORTED = ["ANNS", "SeveralComplexVariables", "ComplexAnalysis", "ToMathlib", "Oka"]
LIBRARIES = [*PROJECTS, *VENDORED, *ADAPTED, *IMPORTED]
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
