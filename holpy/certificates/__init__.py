"""Import certificates: evidence that an outside prover proved a statement HolPy stores unproved.

Nothing here is trusted by the kernel. To the kernel an imported statement stays an unproved
statement; this package only decides what a report may say about it ("verified" or not).
The modules use the standard library only, apart from reading kernel terms.
"""
